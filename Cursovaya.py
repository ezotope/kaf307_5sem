#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Расчёт надёжности невосстанавливаемой системы из 5 элементов.

Схему пользователь РИСУЕТ МЫШКОЙ: блоки Э1…Э5 перетаскиваются из палитры в поле
и соединяются проводами «Вход → … → Выход». Последовательное соединение — блоки
друг за другом, параллельное — несколько блоков между одними и теми же точками.
Система работает, если есть путь от входа к выходу через работающие элементы.

Задаётся интенсивность отказов λ (общая для всех элементов или своя для каждого) и время t.
Расчёт по формулам курсовой работы:

    p_i(t) = e^(-λ t),  q_i(t) = 1 - p_i(t)          (2.1), (2.2)
    P_посл = Π p_i                                    (2.3)
    P_пар  = 1 - Π q_j                                (2.4)
    T_ср   = ∫ P_сист(t) dt                           (2.5)
    λ_сист(t) = -P'_сист(t) / P_сист(t)               (2.6)

Если схема сводится к последовательно-параллельной, показывается пошаговая
свёртка по блокам. Иначе (например, мостик) P находится перебором состояний.

Запуск:  python reliability_app.py        (нужен только стандартный Python с tkinter)
"""
import itertools
import math
import tkinter as tk
import tkinter.font as tkfont
from tkinter import ttk
from typing import Any, Optional

N_ELEMENTS = 5                      # количество резервирующих элементов
SERIES, PARALLEL, ELEMENT = "series", "parallel", "element"
IN, OUT = "in", "out"               # служебные узлы схемы: «Вход» и «Выход»


# =============================================================================
#  1. Структура: дерево (для готовых схем и пошагового расчёта) и граф (то, что рисует пользователь)
# =============================================================================
class Node:
    """Узел дерева: элемент (ELEMENT) либо блок (SERIES / PARALLEL) с детьми."""

    def __init__(self, kind, num=0, children=None):
        self.kind = kind
        self.num = num                                  # номер элемента (для ELEMENT)
        self.children = children if children is not None else []


def used_elements(node):
    if node.kind == ELEMENT:
        return [node.num]
    result = []
    for child in node.children:
        result += used_elements(child)
    return result


def expr(node, top=True):
    """Текстовая запись: → последовательно, ‖ параллельно."""
    if node.kind == ELEMENT:
        return f"Э{node.num}"
    sep: str = " → " if node.kind == SERIES else " ‖ "
    text = sep.join([expr(c, False) for c in node.children])
    return text if top or len(node.children) == 1 else f"({text})"


def _make_block(kind, items):
    """Блок из items; вложенные блоки того же типа сливаются: (1‖2)‖3 = 1‖2‖3."""
    if len(items) == 1:
        return items[0]
    children = []
    for item in items:
        if item.kind == kind:
            children += item.children
        else:
            children.append(item)
    return Node(kind, children=children)


def _succ_map(edges):
    succ = {}
    for a, b in edges:
        succ.setdefault(a, set()).add(b)
    return succ


def _reachable(start, succ):
    """Все узлы, достижимые из start по стрелкам."""
    seen, stack = set(), [start]
    while stack:
        a = stack.pop()
        for b in succ.get(a, ()):
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return seen


def _works(up, succ):
    """Есть ли путь Вход → Выход только через работающие элементы `up`."""
    seen, stack = {IN}, [IN]
    while stack:
        a = stack.pop()
        for b in succ.get(a, ()):
            if b == OUT:
                return True
            if b in up and b not in seen:
                seen.add(b)
                stack.append(b)
    return False


def tree_to_graph(tree):
    """Дерево → набор проводов (a, b). Блоки соединяются «каждый с каждым»."""
    edges = set()

    def build(node):                                    # -> (входы, выходы) узла
        if node.kind == ELEMENT:
            return {node.num}, {node.num}
        parts = [build(c) for c in node.children]
        if node.kind == SERIES:
            for (_, outs), (ins, _) in zip(parts, parts[1:]):
                for a in outs:
                    for b in ins:
                        edges.add((a, b))
            return parts[0][0], parts[-1][1]
        return (set().union(*(p[0] for p in parts)),
                set().union(*(p[1] for p in parts)))

    ins, outs = build(tree)
    edges |= {(IN, b) for b in ins} | {(a, OUT) for a in outs}
    return edges


def reduce_to_tree(used, edges):
    """Граф → дерево, если схема последовательно-параллельная; иначе None.

    Повторяем два шага: сливаем цепочку u→v (у u единственный выход v, у v единственный
    вход u) в последовательный блок, а элементы с одинаковыми входами и выходами —
    в параллельный."""
    nodes = {n: Node(ELEMENT, num=n) for n in used}
    succ = {k: set() for k in list(used) + [IN, OUT]}
    pred = {k: set() for k in succ}
    for a, b in edges:
        succ[a].add(b)
        pred[b].add(a)
    counter = [1000]

    def merge(u, v, kind, preds, succs):
        counter[0] += 1
        w = counter[0]
        node = _make_block(kind, [nodes[u], nodes[v]])
        for x in (u, v):
            for p in pred[x]:
                succ[p].discard(x)
            for s in succ[x]:
                pred[s].discard(x)
            del nodes[x], pred[x], succ[x]
        nodes[w], pred[w], succ[w] = node, set(preds), set(succs)
        for p in preds:
            succ[p].add(w)
        for s in succs:
            pred[s].add(w)

    changed = True
    while changed:
        changed = False
        for u in list(nodes):
            if u in nodes and len(succ[u]) == 1:
                v = next(iter(succ[u]))
                if v in nodes and pred[v] == {u}:
                    merge(u, v, SERIES, pred[u].copy(), succ[v].copy())
                    changed = True
        for u, v in itertools.combinations(list(nodes), 2):
            if u in nodes and v in nodes and pred[u] and pred[u] == pred[v] and succ[u] == succ[v]:
                merge(u, v, PARALLEL, pred[u].copy(), succ[u].copy())
                changed = True

    if len(nodes) == 1:
        (x, node), = nodes.items()
        if pred[x] == {IN} and succ[x] == {OUT}:
            _sort_parallel(node)
            return node if node.kind != ELEMENT else Node(SERIES, children=[node])
    return None


def _sort_parallel(node):
    """Параллельные ветви записываем по возрастанию номеров элементов (для читаемого отчёта)."""
    for child in node.children:
        _sort_parallel(child)
    if node.kind == PARALLEL:
        node.children.sort(key=lambda c: min(used_elements(c)))


# =============================================================================
#  2. Расчёт
# =============================================================================
def _poly_mul(a, b):
    # Многочлен хранится как {маска элементов: коэффициент}: маска — произведение x_i = e^(-λ_i t)
    # по входящим в неё элементам, т.е. слагаемое c·e^(-(Σλ_i)·t). Элементы в множителях
    # не повторяются, поэтому перемножение масок = объединение (|).
    res = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            res[ma | mb] = res.get(ma | mb, 0.0) + ca * cb
    return res


def _nice(x):
    """Округляет x вверх до «красивого» числа (для оси времени)."""
    mag = 10 ** math.floor(math.log10(x))
    for f in (1, 2, 2.5, 5, 10):
        if x <= f * mag:
            return f * mag
    return 10 * mag


class Analysis:
    """Расчёт схемы: used — номера элементов, edges — провода, lam — {номер: λ}, t — время."""

    def __init__(self, used, edges, lam, t):
        self.used, self.edges, self.lam, self.t = sorted(used), set(edges), lam, t
        self.p = {n: math.exp(-lam[n] * t) for n in self.used}
        self.q = {n: -math.expm1(-lam[n] * t) for n in self.used}
        succ = _succ_map(self.edges)

        # Перебор всех 2^n состояний: P — сумма вероятностей рабочих, Q — нерабочих.
        # Заодно собираем P(t) в виде суммы экспонент (для точных T_ср и λ(t)).
        self.P = self.Q = 0.0
        poly, working = {}, []
        for bits in range(1 << len(self.used)):
            up = {n for i, n in enumerate(self.used) if (bits >> i) & 1}
            prob, term = 1.0, {0: 1.0}
            for n in self.used:
                bit = 1 << (n - 1)
                if n in up:
                    prob *= self.p[n]
                    term = _poly_mul(term, {bit: 1.0})
                else:
                    prob *= self.q[n]
                    term = _poly_mul(term, {0: 1.0, bit: -1.0})
            if _works(up, succ):
                self.P += prob
                working.append(up)
                for mask, c in term.items():
                    poly[mask] = poly.get(mask, 0.0) + c
            else:
                self.Q += prob
        self.n_working = len(working)
        self.paths = sorted((s for s in working if not any(o < s for o in working)),
                            key=lambda s: (len(s), sorted(s)))          # минимальные пути

        self.terms = []                                                 # (коэффициент, Λ)
        for mask, c in poly.items():
            if mask and abs(c) > 1e-12:
                big_lam = sum(lm for n, lm in lam.items() if (mask >> (n - 1)) & 1)
                self.terms.append((c, big_lam))
        self.Tcp = sum(c / big_lam for c, big_lam in self.terms)
        self.tmax = _nice(max(4 * self.Tcp, 1.2 * t, 1e-12))
        self.lam_sys = self.hazard_at(t)

        # Пошаговая свёртка — только для последовательно-параллельных схем
        self.tree = reduce_to_tree(self.used, self.edges)
        self.steps = self._fold(self.tree) if self.tree is not None else None

    def _fold(self, tree):
        steps, counter = [], [0]

        def walk(node, is_root):
            if node.kind == ELEMENT:
                return f"Э{node.num}", self.p[node.num], self.q[node.num]
            kids = [walk(c, False) for c in node.children]
            if node.kind == SERIES:
                P = 1.0
                for _, pk, _ in kids:
                    P *= pk
                Q = 1.0 - P
            else:
                Q = 1.0
                for _, _, qk in kids:
                    Q *= qk
                P = 1.0 - Q
            if is_root:
                name = "Система"
            else:
                counter[0] += 1
                name = f"B{counter[0]}"
            steps.append({"name": name, "kind": node.kind, "kids": kids, "P": P, "Q": Q})
            return name, P, Q

        walk(tree, True)
        return steps

    def P_at(self, t):
        v = sum(c * math.exp(-big_lam * t) for c, big_lam in self.terms)
        return min(1.0, max(0.0, v))

    def hazard_at(self, t):
        den = sum(c * math.exp(-big_lam * t) for c, big_lam in self.terms)
        if den <= 1e-300:
            return None
        return sum(c * big_lam * math.exp(-big_lam * t) for c, big_lam in self.terms) / den


# =============================================================================
#  3. Форматирование и текст отчёта
# =============================================================================
_SUP = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")


def fmt_sci(x, digits=4):
    if x == 0:
        return "0"
    mant, exp = f"{x:.{digits - 1}e}".split("e")
    if "." in mant:
        mant = mant.rstrip("0").rstrip(".")
    return f"{mant.replace('.', ',')}·10{str(int(exp)).translate(_SUP)}"


def fmt_p(x):
    """Вероятность: 6 знаков после запятой, а совсем малые значения — в научной записи."""
    if 0 < x < 1e-4:
        return fmt_sci(x)
    return f"{x:.6f}".replace(".", ",")


def fmt_num(x):
    if abs(x) >= 1000:
        return f"{x:,.0f}".replace(",", " ")
    return f"{x:g}".replace(".", ",")


def fmt_hours(x):
    """Часы с разделителем тысяч (пробел) и десятичной запятой: 16 927,92"""
    return f"{x:,.2f}".replace(",", " ").replace(".", ",")


def build_report(an):
    out = []
    add = out.append
    lams = sorted(set(an.lam.values()))
    add("ИСХОДНЫЕ ДАННЫЕ")
    if len(lams) == 1:
        add(f"  λ = {fmt_sci(lams[0])} ч⁻¹ (одинакова для всех элементов)")
    else:
        add("  λ задана для каждого элемента отдельно (см. п. 1)")
    add(f"  t = {fmt_num(an.t)} ч")
    if an.tree is not None:
        add(f"  Схема: {expr(an.tree)}")
        add("  (→ последовательное соединение, ‖ параллельное)")
    else:
        add("  Схема: не последовательно-параллельная (например, мостиковая)")
    add("")
    add("1. ЭЛЕМЕНТЫ    p = e^(-λ·t),  q = 1 - p")
    for n in an.used:
        add(f"  Э{n}:  λ·t = {fmt_p(an.lam[n] * an.t)}   p = {fmt_p(an.p[n])}   q = {fmt_p(an.q[n])}")
    add("")
    if an.steps is not None:
        add("2. СВЁРТКА СХЕМЫ (по блокам, снизу вверх)")
        for st in an.steps:
            names = [k[0] for k in st["kids"]]
            sep = " → " if st["kind"] == SERIES else " ‖ "
            add(f"  {st['name']} = {sep.join(names)}")
            if st["kind"] == SERIES:
                f_sym = "·".join(f"p({nm})" for nm in names)
                f_num = "·".join(fmt_p(k[1]) for k in st["kids"])
                add(f"      P = {f_sym} = {f_num} = {fmt_p(st['P'])}")
                add(f"      Q = 1 - P = {fmt_p(st['Q'])}")
            else:
                f_sym = "·".join(f"q({nm})" for nm in names)
                f_num = "·".join(fmt_p(k[2]) for k in st["kids"])
                add(f"      Q = {f_sym} = {f_num} = {fmt_p(st['Q'])}")
                add(f"      P = 1 - Q = {fmt_p(st['P'])}")
    else:
        paths = ", ".join("{" + ", ".join(f"Э{n}" for n in sorted(s)) + "}" for s in an.paths)
        add("2. РАСЧЁТ ПЕРЕБОРОМ СОСТОЯНИЙ (схема не сводится к последовательно-параллельной)")
        add(f"  Минимальные пути Вход → Выход: {paths}")
        add(f"  Работоспособных состояний: {an.n_working} из {2 ** len(an.used)}")
        add("  P = сумма вероятностей работоспособных состояний, Q = 1 - P")
    add("")
    add("3. ИТОГ")
    add(f"  Вероятность безотказной работы  P(t) = {fmt_p(an.P)}")
    add(f"  Вероятность отказа              Q(t) = {fmt_p(an.Q)}")
    add(f"  Средняя наработка до отказа     Tср  = {fmt_hours(an.Tcp)} ч")
    h = an.lam_sys
    add(f"  Интенсивность отказов системы   λ(t) = {'—' if h is None else fmt_sci(h)} ч⁻¹")
    add("")
    add("4. ДИНАМИКА ПОКАЗАТЕЛЕЙ ВО ВРЕМЕНИ")
    add(f"  {'t, ч':>10}  {'P(t)':>10}  {'Q(t)':>10}  {'λ(t), ч⁻¹':>12}")
    for i in range(11):
        tt = an.tmax * i / 10
        P = an.P_at(tt)
        hz = an.hazard_at(tt)
        hz_txt = "—" if hz is None else fmt_sci(hz)
        add(f"  {fmt_num(tt):>10}  {fmt_p(P):>10}  {fmt_p(1 - P):>10}  {hz_txt:>12}")
    return "\n".join(out)


# =============================================================================
#  4. Поле для рисования схемы (чистая логика, без tkinter — поэтому её можно тестировать)
# =============================================================================
BOX_W, BOX_H = 64, 36               # размер блока-элемента
PALETTE_H = 64                      # высота палитры сверху
PALETTE_X0, PALETTE_STEP = 190, 84
TERM_R, PORT_R, SNAP = 16, 6, 10    # радиус «Вход/Выход», радиус кружка-порта, шаг сетки
STUB, BUS, GAP = 24, 24, 24         # отступы при авто-раскладке готовых схем


def _measure(node, memo):
    """Размеры узла дерева: (ширина, высота, y линии соединения от верха)."""
    key = id(node)
    if key in memo:
        return memo[key]
    if node.kind == ELEMENT:
        res = (BOX_W + 2 * STUB, BOX_H, BOX_H / 2)
    else:
        sizes = [_measure(c, memo) for c in node.children]
        if node.kind == SERIES:
            ay = max(s[2] for s in sizes)
            below = max(s[1] - s[2] for s in sizes)
            res = (sum(s[0] for s in sizes), ay + below, ay)
        elif len(sizes) == 1:
            res = sizes[0]
        else:
            w = max(s[0] for s in sizes) + 2 * BUS
            h = sum(s[1] for s in sizes) + GAP * (len(sizes) - 1)
            last_top = h - sizes[-1][1]
            res = (w, h, (sizes[0][2] + last_top + sizes[-1][2]) / 2)
    memo[key] = res
    return res


def _layout(node, x, top, memo, pos):
    """Записывает в pos[номер] = (x, y) левый верхний угол каждого блока."""
    w, h, ay = _measure(node, memo)
    if node.kind == ELEMENT:
        pos[node.num] = (x + STUB, top)
    elif node.kind == SERIES:
        cx = x
        for child in node.children:
            cw, _, cay = _measure(child, memo)
            _layout(child, cx, top + ay - cay, memo, pos)
            cx += cw
    elif len(node.children) == 1:
        _layout(node.children[0], x, top, memo, pos)
    else:
        inner = w - 2 * BUS
        cy = top
        for child in node.children:
            cw, ch, _ = _measure(child, memo)
            _layout(child, x + BUS + (inner - cw) / 2, cy, memo, pos)
            cy += ch + GAP


def _dist_to_segment(px, py, x1, y1, x2, y2):
    dx, dy = x2 - x1, y2 - y1
    if dx == 0 and dy == 0:
        return math.hypot(px - x1, py - y1)
    k = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / (dx * dx + dy * dy)))
    return math.hypot(px - (x1 + k * dx), py - (y1 + k * dy))


class Scheme:
    """Нарисованная схема: блоки pos[номер]=(x, y) и провода edges {(откуда, куда)}.
    Узлы проводов: номера 1..5, а также IN («Вход») и OUT («Выход»)."""

    def __init__(self, width=900, height=380):
        self.pos = {}
        self.edges = set()
        self.selected: Any = None                     # номер выделенного блока или None
        self.set_size(width, height)

    def set_size(self, w, h):
        self.w, self.h = w, h
        cy = PALETTE_H + (h - PALETTE_H) / 2
        cy = round((cy - BOX_H / 2) / SNAP) * SNAP + BOX_H / 2        # на одной линии с блоками на сетке
        self.in_xy = (TERM_R + 24, cy)
        self.out_xy = (w - TERM_R - 24, cy)

    def clear(self):
        self.pos, self.edges, self.selected = {}, set(), None

    # ------------------------------------------------------------- геометрия
    def palette_box(self, n):
        x = PALETTE_X0 + (n - 1) * PALETTE_STEP
        y = (PALETTE_H - BOX_H) / 2
        return (x, y, x + BOX_W, y + BOX_H)

    def box(self, n):
        x, y = self.pos[n]
        return (x, y, x + BOX_W, y + BOX_H)

    def out_anchor(self, node):
        if node == IN:
            return (self.in_xy[0] + TERM_R, self.in_xy[1])
        x, y = self.pos[node]
        return (x + BOX_W, y + BOX_H / 2)

    def in_anchor(self, node):
        if node == OUT:
            return (self.out_xy[0] - TERM_R, self.out_xy[1])
        x, y = self.pos[node]
        return (x, y + BOX_H / 2)

    def wire_points(self, edge):
        """Ломаная провода (плоский список x1,y1,x2,y2,...): горизонталь–вертикаль–горизонталь."""
        x1, y1 = self.out_anchor(edge[0])
        x2, y2 = self.in_anchor(edge[1])
        if abs(y1 - y2) < 0.5:
            return [x1, y1, x2, y2]
        mx = (x1 + x2) / 2
        return [x1, y1, mx, y1, mx, y2, x2, y2]

    def _clamp_snap(self, x, y):
        x = min(max(x, 4), self.w - BOX_W - 4)
        y = min(max(y, PALETTE_H + 6), self.h - BOX_H - 6)
        return (round(x / SNAP) * SNAP, round(y / SNAP) * SNAP)

    # ------------------------------------------------------ что под курсором
    def element_at(self, x, y, margin=0):
        for n in reversed(list(self.pos)):
            x1, y1, x2, y2 = self.box(n)
            if x1 - margin <= x <= x2 + margin and y1 - margin <= y <= y2 + margin:
                return n
        return None

    def wire_at(self, x, y, tol=7):
        best, best_d = None, tol
        for edge in self.edges:
            pts = self.wire_points(edge)
            for i in range(0, len(pts) - 2, 2):
                d = _dist_to_segment(x, y, pts[i], pts[i + 1], pts[i + 2], pts[i + 3])
                if d <= best_d:
                    best, best_d = edge, d
        return best

    def hit(self, x, y):
        """Что под курсором: ('palette', n) | ('port', узел) | ('element', n) | ('wire', провод) | None."""
        if y < PALETTE_H:
            for n in range(1, N_ELEMENTS + 1):
                x1, y1, x2, y2 = self.palette_box(n)
                if x1 <= x <= x2 and y1 <= y <= y2:
                    return ("palette", n)
            return None
        if math.hypot(x - self.in_xy[0], y - self.in_xy[1]) <= TERM_R:
            return ("port", IN)
        for n in self.pos:
            ox, oy = self.out_anchor(n)
            if math.hypot(x - ox, y - oy) <= PORT_R + 3:
                return ("port", n)
        n = self.element_at(x, y)
        if n is not None:
            return ("element", n)
        edge = self.wire_at(x, y)
        if edge is not None:
            return ("wire", edge)
        return None

    def node_at(self, x, y):
        """Узел, на который можно «бросить» конец провода: блок или «Выход»."""
        if y < PALETTE_H:
            return None
        n = self.element_at(x, y, margin=4)
        if n is not None:
            return n
        if math.hypot(x - self.out_xy[0], y - self.out_xy[1]) <= TERM_R + 8:
            return OUT
        return None

    # --------------------------------------------------------------- правки
    def can_connect(self, a, b):
        if a == b or a == OUT or b == IN or (a == IN and b == OUT) or (a, b) in self.edges:
            return False
        for node in (a, b):
            if node not in (IN, OUT) and node not in self.pos:
                return False
        return a not in _reachable(b, _succ_map(self.edges))        # без циклов

    def connect(self, a, b):
        if self.can_connect(a, b):
            self.edges.add((a, b))
            return True
        return False

    def remove_element(self, n):
        self.pos.pop(n, None)
        self.edges = {e for e in self.edges if n not in e}
        if self.selected == n:
            self.selected = None

    def remove_edge(self, edge):
        self.edges.discard(edge)

    def move_to(self, n, x, y):
        self.pos[n] = self._clamp_snap(x, y)

    def drop_new(self, n, x, y):
        """Бросить блок n из палитры в точку (x, y). Возвращает, что произошло:
        'parallel' (на другой блок), 'series' (на провод), 'free' (в пустое место) или None."""
        if n in self.pos or not 1 <= n <= N_ELEMENTS:
            return None
        target = self.element_at(x, y)
        if target is not None:
            return self._add_parallel(n, target)
        edge = self.wire_at(x, y)
        self.pos[n] = self._clamp_snap(x - BOX_W / 2, y - BOX_H / 2)
        if edge is not None:                                        # встаёт «в разрыв» провода
            self.edges.discard(edge)
            self.edges.add((edge[0], n))
            self.edges.add((n, edge[1]))
            return "series"
        return "free"

    def _add_parallel(self, n, target):
        """Новый блок n рядом с target с теми же входами и выходами."""
        tx, ty = self.pos[target]
        step = BOX_H + 24
        spot = None
        for sign in (1, -1):                                       # сначала вниз, потом вверх
            for k in range(1, 8):
                y = ty + sign * k * step
                if not PALETTE_H + 6 <= y <= self.h - BOX_H - 6:
                    break
                if all(abs(ox - tx) >= BOX_W or abs(oy - y) >= BOX_H for ox, oy in self.pos.values()):
                    spot = (tx, y)
                    break
            if spot:
                break
        if spot is None:
            spot = (tx + BOX_W + 20, ty)
        self.pos[n] = self._clamp_snap(*spot)
        for a, b in list(self.edges):
            if b == target:
                self.edges.add((a, n))
            if a == target:
                self.edges.add((n, b))
        return "parallel"

    # ------------------------------------------------------------ для расчёта
    def useful(self):
        """Блоки, лежащие на каком-нибудь пути Вход → Выход (остальные в расчёте не участвуют)."""
        fwd = _reachable(IN, _succ_map(self.edges))
        bwd = _reachable(OUT, _succ_map({(b, a) for a, b in self.edges}))
        return sorted(n for n in self.pos if n in fwd and n in bwd)

    def analysis_edges(self):
        keep = set(self.useful()) | {IN, OUT}
        return {(a, b) for a, b in self.edges if a in keep and b in keep}

    # -------------------------------------------------------- готовые схемы
    def load_tree(self, tree):
        """Разложить схему из дерева (последовательно-параллельную) и нарисовать провода."""
        self.clear()
        self.edges = tree_to_graph(tree)
        memo = {}
        w, h, ay = _measure(tree, memo)
        x0 = (self.in_xy[0] + self.out_xy[0]) / 2 - w / 2
        y0 = min(self.in_xy[1] - ay, self.h - h - 22)          # снизу запас под подпись λ
        y0 = max(y0, PALETTE_H + 8)
        raw = {}
        _layout(tree, x0, y0, memo, raw)
        for n, (x, y) in raw.items():
            self.pos[n] = self._clamp_snap(x, y)

    def load_bridge(self):
        """Мостиковая схема: пути {1,3}, {2,4}, {1,5,4}, {2,5,3}."""
        self.clear()
        cx, cy = (self.in_xy[0] + self.out_xy[0]) / 2, self.in_xy[1]
        place = {1: (-170, -90), 2: (-170, 54), 5: (-32, -18), 3: (100, -90), 4: (100, 54)}
        for n, (dx, dy) in place.items():
            self.pos[n] = self._clamp_snap(cx + dx, cy + dy)
        self.edges = {(IN, 1), (IN, 2), (1, 3), (2, 4), (1, 5), (2, 5), (5, 3), (5, 4), (3, OUT), (4, OUT)}


def _E(n):
    return Node(ELEMENT, num=n)


def _B(kind, *children):
    return Node(kind, children=list(children))


PRESETS = [
    ("Э1 → (Э2 ‖ Э3 ‖ (Э4 → Э5))",
     lambda sc: sc.load_tree(_B(SERIES, _E(1), _B(PARALLEL, _E(2), _E(3), _B(SERIES, _E(4), _E(5)))))),
    ("(Э1 ‖ Э2) → (Э3 ‖ Э4) → Э5",
     lambda sc: sc.load_tree(_B(SERIES, _B(PARALLEL, _E(1), _E(2)), _B(PARALLEL, _E(3), _E(4)), _E(5)))),
    ("(Э1 → Э2) ‖ (Э3 → Э4) ‖ Э5",
     lambda sc: sc.load_tree(_B(PARALLEL, _B(SERIES, _E(1), _E(2)), _B(SERIES, _E(3), _E(4)), _E(5)))),
    ("Все последовательно",
     lambda sc: sc.load_tree(_B(SERIES, *[_E(i) for i in range(1, N_ELEMENTS + 1)]))),
    ("Все параллельно",
     lambda sc: sc.load_tree(_B(PARALLEL, *[_E(i) for i in range(1, N_ELEMENTS + 1)]))),
    ("Мостиковая схема (не сводится к ПП)", lambda sc: sc.load_bridge()),
    ("Пустое поле", lambda sc: sc.clear()),
]


# =============================================================================
#  5. Рисование: чистые функции, возвращающие примитивы для Canvas
#     ("line", [x1,y1,x2,y2,...], цвет, толщина, dash)
#     ("rect", x1, y1, x2, y2, заливка, контур, толщина, dash)
#     ("oval", x1, y1, x2, y2, заливка, контур, толщина)
#     ("poly", [x1,y1,...], заливка)
#     ("text", x, y, строка, anchor, цвет, размер, bold)
# =============================================================================
LINE_COLOR = "#444444"
ELEM_FILL, ELEM_EDGE = "#e8f0fe", "#2a6fdb"
IDLE_FILL, IDLE_EDGE = "#f1f1f1", "#a8a8a8"
ACCENT, OK_COLOR = "#e07b00", "#2e7d32"
P_COLOR, Q_COLOR = "#2a6fdb", "#e07b00"


def _arrow(pts, color):
    x1, x2, y2 = pts[-4], pts[-2], pts[-1]
    d = 1 if x2 >= x1 else -1
    return ("poly", [x2, y2, x2 - d * 9, y2 - 4.5, x2 - d * 9, y2 + 4.5], color)


def scheme_primitives(sc, drag=None, captions=None):
    """Всё поле: палитра, провода, блоки, «Вход/Выход» и подсказки при перетаскивании.
    captions — необязательные подписи под блоками {номер: текст} (например, λ элемента)."""
    out = []
    useful = set(sc.useful())
    live = useful | {IN, OUT}

    # палитра
    out.append(("rect", 0, 0, sc.w, PALETTE_H, "#f3f5f9", "", 0, None))
    out.append(("line", [0, PALETTE_H, sc.w, PALETTE_H], "#c9cfda", 1, None))
    out.append(("text", 14, PALETTE_H / 2, "Блоки:", "w", "#444444", 11, True))
    for n in range(1, N_ELEMENTS + 1):
        x1, y1, x2, y2 = sc.palette_box(n)
        placed = n in sc.pos
        out.append(("rect", x1, y1, x2, y2, "#ececec" if placed else ELEM_FILL,
                    "#bdbdbd" if placed else ELEM_EDGE, 2, None))
        out.append(("text", (x1 + x2) / 2, (y1 + y2) / 2, f"Э{n}", "center",
                    "#999999" if placed else "#222222", 11, True))
    out.append(("text", PALETTE_X0 + N_ELEMENTS * PALETTE_STEP, PALETTE_H / 2,
                "← перетащите блок в поле", "w", "#777777", 10, False))

    # провода
    for edge in sorted(sc.edges, key=str):
        pts = sc.wire_points(edge)
        color = LINE_COLOR if edge[0] in live and edge[1] in live else "#b5b5b5"
        out.append(("line", pts, color, 2, None))
        out.append(_arrow(pts, color))

    # «Вход» и «Выход»
    for node, (cx, cy), label in ((IN, sc.in_xy, "Вход"), (OUT, sc.out_xy, "Выход")):
        out.append(("oval", cx - TERM_R, cy - TERM_R, cx + TERM_R, cy + TERM_R, "#e6f4ea", OK_COLOR, 2))
        out.append(("text", cx, cy - TERM_R - 4, label, "s", "#2e5d34", 10, True))
    ix, iy = sc.in_xy
    out.append(("oval", ix + TERM_R - PORT_R, iy - PORT_R, ix + TERM_R + PORT_R, iy + PORT_R, OK_COLOR, OK_COLOR, 1))

    # блоки
    for n in sc.pos:
        x1, y1, x2, y2 = sc.box(n)
        active = n in useful
        edge_col = ELEM_EDGE if active else IDLE_EDGE
        sel = sc.selected == n
        out.append(("rect", x1, y1, x2, y2, ELEM_FILL if active else IDLE_FILL,
                    ACCENT if sel else edge_col, 3 if sel else 2, None if active else (4, 3)))
        out.append(("text", (x1 + x2) / 2, (y1 + y2) / 2, f"Э{n}", "center",
                    "#222222" if active else "#888888", 11, True))
        ym = (y1 + y2) / 2
        if captions and n in captions:
            out.append(("text", (x1 + x2) / 2, y2 + 4, captions[n], "n",
                        "#555555" if active else "#999999", 8, False))
        out.append(("oval", x1 - 4, ym - 4, x1 + 4, ym + 4, "white", edge_col, 2))               # вход
        out.append(("oval", x2 - PORT_R, ym - PORT_R, x2 + PORT_R, ym + PORT_R, edge_col, edge_col, 1))  # выход

    # подсказка для пустого поля
    if not sc.pos and not sc.edges:
        out.append(("text", sc.w / 2, PALETTE_H + (sc.h - PALETTE_H) / 2 + 40,
                    "Перетащите сюда блоки Э1…Э5 и соедините их проводами:\n"
                    "Вход → блок → … → Выход", "center", "#8a8a8a", 12, False))

    # то, что происходит при перетаскивании
    if drag:
        px, py = drag["xy"]
        if drag["mode"] == "new" and py > PALETTE_H:
            target = sc.element_at(px, py)
            wire = None if target is not None else sc.wire_at(px, py)
            if target is not None:
                x1, y1, x2, y2 = sc.box(target)
                out.append(("rect", x1 - 3, y1 - 3, x2 + 3, y2 + 3, "", ACCENT, 3, None))
                label = f"параллельно Э{target}"
            elif wire is not None:
                out.append(("line", sc.wire_points(wire), ACCENT, 4, None))
                label = "в разрыв провода (последовательно)"
            else:
                label = "поставить здесь"
            out.append(("rect", px - BOX_W / 2, py - BOX_H / 2, px + BOX_W / 2, py + BOX_H / 2,
                        "#dbe7ff", ELEM_EDGE, 2, (4, 3)))
            out.append(("text", px, py, f"Э{drag['num']}", "center", "#222222", 11, True))
            out.append(("text", px + BOX_W / 2 + 8, py - BOX_H / 2 - 6, label, "w", "#b25e00", 10, True))
        elif drag["mode"] == "wire":
            src = drag["src"]
            x1, y1 = sc.out_anchor(src)
            target = sc.node_at(px, py)
            good = target is not None and sc.can_connect(src, target)
            col = OK_COLOR if good else "#888888"
            out.append(("line", [x1, y1, px, py], col, 2, (5, 3)))
            if good:
                if target == OUT:
                    cx, cy = sc.out_xy
                    out.append(("oval", cx - TERM_R - 3, cy - TERM_R - 3, cx + TERM_R + 3, cy + TERM_R + 3, "", OK_COLOR, 3))
                else:
                    bx1, by1, bx2, by2 = sc.box(target)
                    out.append(("rect", bx1 - 3, by1 - 3, bx2 + 3, by2 + 3, "", OK_COLOR, 3, None))
    return out


def plot_primitives(an, W, H):
    """График P(t) и Q(t) в области W×H пикселей."""
    L, R, T, B = 64, 40, 56, 48
    pw, ph = max(W - L - R, 10), max(H - T - B, 10)
    tmax = an.tmax

    def X(tt):
        return L + tt / tmax * pw

    def Y(v):
        return T + (1 - v) * ph

    out = []
    for i in range(6):
        v = i / 5
        out.append(("line", [L, Y(v), L + pw, Y(v)], "#e3e3e3", 1, None))
        out.append(("text", L - 8, Y(v), f"{v:.1f}".replace(".", ","), "e", "#555555", 9, False))
        tt = tmax * v
        out.append(("line", [X(tt), T, X(tt), T + ph], "#efefef", 1, None))
        out.append(("text", X(tt), T + ph + 8, fmt_num(tt), "n", "#555555", 9, False))
    out.append(("line", [L, T, L, T + ph, L + pw, T + ph], "#555555", 1, None))
    out.append(("text", L + pw / 2, H - 6, "t, ч", "s", "#333333", 10, False))

    steps = 160
    p_pts, q_pts = [], []
    for i in range(steps + 1):
        tt = tmax * i / steps
        P = an.P_at(tt)
        p_pts += [X(tt), Y(P)]
        q_pts += [X(tt), Y(1 - P)]
    out.append(("line", q_pts, Q_COLOR, 2.5, None))
    out.append(("line", p_pts, P_COLOR, 2.5, None))

    if 0 <= an.t <= tmax:                                  # отметка заданного времени
        out.append(("line", [X(an.t), T, X(an.t), T + ph], "#888888", 1, (4, 3)))
        out.append(("text", X(an.t) + 6, T + 10, f"t = {fmt_num(an.t)} ч", "w", "#333333", 9, False))
        for v, col in ((an.P, P_COLOR), (an.Q, Q_COLOR)):
            out.append(("rect", X(an.t) - 3, Y(v) - 3, X(an.t) + 3, Y(v) + 3, col, col, 1, None))

    out.append(("text", L, 12, "— P(t) — вероятность безотказной работы", "w", P_COLOR, 10, True))
    out.append(("text", L, 30, "— Q(t) — вероятность отказа", "w", Q_COLOR, 10, True))
    return out


def draw_primitives(canvas, prims):
    for p in prims:
        kind = p[0]
        if kind == "line":
            _, pts, color, width, dash = p
            canvas.create_line(*pts, fill=color, width=width, dash=dash)
        elif kind == "rect":
            _, x1, y1, x2, y2, fill, outline, width, dash = p
            canvas.create_rectangle(x1, y1, x2, y2, fill=fill, outline=outline, width=width, dash=dash)
        elif kind == "oval":
            _, x1, y1, x2, y2, fill, outline, width = p
            canvas.create_oval(x1, y1, x2, y2, fill=fill, outline=outline, width=width)
        elif kind == "poly":
            _, pts, fill = p
            canvas.create_polygon(*pts, fill=fill, outline=fill)
        elif kind == "text":
            _, x, y, s, anchor, color, size, bold = p
            canvas.create_text(x, y, text=s, anchor=anchor, fill=color, justify="center",
                               font=("Arial", size, "bold" if bold else "normal"))


# =============================================================================
#  6. Интерфейс
# =============================================================================
def parse_num(s):
    """Число из строки; допускается запятая и запись вида 4.1e-5."""
    try:
        v = float(s.strip().replace(",", "."))
    except ValueError:
        return None
    return v if math.isfinite(v) else None


def fmt_percent(x):
    s = f"{x * 100:.2f}"
    if s == "100.00" and x < 1:
        return "более 99,99 %"
    return s.replace(".", ",") + " %"


DEFAULT_HINT = ("Подсказка: перетащите блок Э1…Э5 из палитры в поле и соедините блоки проводами "
                "от «Вход» до «Выход».")

STEP2_TEXT = ("• Перетащите блок Э1…Э5 из палитры в поле.\n"
              "• Последовательно — блоки друг за другом. Бросьте новый блок на провод, "
              "и он встанет в разрыв.\n"
              "• Параллельно — бросьте новый блок на другой блок, и рядом появится вторая ветвь.\n"
              "• Провод — потяните от кружка справа у блока и отпустите на другом блоке "
              "или на «Выход».\n"
              "• Правая кнопка мыши — удалить блок или провод.")

NO_PATH_HINT = ("Пока нет пути от «Вход» к «Выход». Соедините блоки проводами: "
                "потяните от кружка справа у «Вход» к блоку, затем от блока к следующему и к «Выход».")

ACCENT_BLUE = "#2a6fdb"


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Калькулятор надёжности системы")
        self.geometry(f"1240x{min(840, self.winfo_screenheight() - 80)}")
        self.minsize(1080, 640)
        self.configure(bg="#f4f6fa")

        self.scheme = Scheme(900, 380)
        self.drag = None
        self.analysis = None
        self.history = []                      # снимки схемы для «Отменить»
        self._loaded = False
        self._syncing = False                  # идёт копирование общей λ в поля элементов

        self._setup_style()
        self._build_ui()
        self.lam_var.trace_add("write", lambda *_: self.on_lam_change())
        for var in self.elem_vars.values():
            var.trace_add("write", lambda *_: self.on_lam_change())
        self.t_var.trace_add("write", lambda *_: self.recalc())
        self.bind_all("<Control-z>", lambda e: self.undo())
        self.bind_all("<Control-Z>", lambda e: self.undo())
        self.after(250, self.show_welcome)     # приветствие поверх главного окна

    # ------------------------------------------------------------ оформление
    def _setup_style(self):
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TFrame", background="#f4f6fa")
        style.configure("TLabel", background="#f4f6fa")
        style.configure("TLabelframe", background="#f4f6fa")
        style.configure("TLabelframe.Label", background="#f4f6fa", font=("Arial", 10, "bold"),
                        foreground="#1f3b73")
        style.configure("Accent.TButton", background=ACCENT_BLUE, foreground="white",
                        font=("Arial", 11, "bold"), padding=8)
        style.map("Accent.TButton", background=[("active", "#1f5bbf")])
        style.configure("TButton", padding=5)

    def _card(self, parent, column, title, color):
        """Карточка с крупным числом; возвращает Label, в который потом пишется значение."""
        frame = tk.Frame(parent, bg="white", highlightbackground="#d5dbe6", highlightthickness=1,
                         padx=14, pady=8)
        frame.grid(row=0, column=column, sticky="ew", padx=(0 if column == 0 else 8, 0))
        parent.columnconfigure(column, weight=1)
        tk.Label(frame, text=title, bg="white", fg="#555555", font=("Arial", 9)).pack(anchor="w")
        value = tk.Label(frame, text="—", bg="white", fg=color, font=("Arial", 20, "bold"))
        value.pack(anchor="w")
        return value

    # ---------------------------------------------------------------- виджеты
    def _build_ui(self):
        banner = tk.Frame(self, bg=ACCENT_BLUE)
        banner.pack(fill="x")
        tk.Label(banner, text="Калькулятор надёжности системы", bg=ACCENT_BLUE, fg="white",
                 font=("Arial", 16, "bold")).pack(side="left", padx=16, pady=(8, 8))
        tk.Label(banner, text="нарисуйте схему из блоков — расчёт появится сразу", bg=ACCENT_BLUE,
                 fg="#dbe7ff", font=("Arial", 10)).pack(side="left")
        ttk.Button(banner, text="Справка", command=self.show_welcome).pack(side="right", padx=12)

        self.hint = tk.Label(self, text=DEFAULT_HINT, bg="#e9edf5", fg="#444444", anchor="w",
                             font=("Arial", 10), padx=12, pady=4)
        self.hint.pack(side="bottom", fill="x")

        left = ttk.Frame(self, padding=10)
        left.pack(side="left", fill="y")
        right = ttk.Frame(self, padding=(0, 10, 10, 6))
        right.pack(side="left", fill="both", expand=True)

        # --- шаг 1
        params = ttk.LabelFrame(left, text="Шаг 1. Исходные данные", padding=10)
        params.pack(fill="x")
        self.same_var = tk.BooleanVar(value=True)
        self.lam_var = tk.StringVar(value="4.1e-5")
        self.elem_vars = {n: tk.StringVar(value="4.1e-5") for n in range(1, N_ELEMENTS + 1)}
        self.t_var = tk.StringVar(value="990")
        entry_font = ("Arial", 11)

        ttk.Checkbutton(params, text="Одинаковая λ для всех элементов", variable=self.same_var,
                        command=self.on_same_toggle).grid(row=0, column=0, columnspan=4, sticky="w")
        ttk.Label(params, text="λ всех элементов, 1/ч").grid(row=1, column=0, columnspan=2,
                                                            sticky="w", pady=(6, 0))
        self.lam_entry = ttk.Entry(params, textvariable=self.lam_var, width=12, font=entry_font)
        self.lam_entry.grid(row=1, column=2, columnspan=2, sticky="e", pady=(6, 0))
        ttk.Label(params, text="Или своя λ для каждого элемента (снимите флажок):",
                  foreground="#777777").grid(row=2, column=0, columnspan=4, sticky="w", pady=(8, 2))
        self.elem_entries = {}
        for i, n in enumerate(range(1, N_ELEMENTS + 1)):
            row, col = 3 + i // 2, (i % 2) * 2
            ttk.Label(params, text=f"Э{n}").grid(row=row, column=col, sticky="e", padx=(0 if col == 0 else 10, 4))
            entry = ttk.Entry(params, textvariable=self.elem_vars[n], width=9, font=entry_font)
            entry.grid(row=row, column=col + 1, sticky="w", pady=1)
            self.elem_entries[n] = entry
        ttk.Label(params, text="λ можно вводить так: 4.1e-5 или 0.000041",
                  foreground="#777777").grid(row=6, column=0, columnspan=4, sticky="w", pady=(2, 8))
        ttk.Label(params, text="Время работы t, ч").grid(row=7, column=0, columnspan=2, sticky="w")
        ttk.Entry(params, textvariable=self.t_var, width=12, font=entry_font).grid(
            row=7, column=2, columnspan=2, sticky="e", pady=2)
        self.apply_same_state()

        # --- шаг 2
        tools = ttk.LabelFrame(left, text="Шаг 2. Нарисуйте схему", padding=10)
        tools.pack(fill="x", pady=(10, 0))
        ttk.Label(tools, text=STEP2_TEXT, wraplength=310, justify="left").pack(anchor="w")
        ttk.Label(tools, text="Или возьмите готовую схему:").pack(anchor="w", pady=(10, 2))
        self.preset_box = ttk.Combobox(tools, values=[p[0] for p in PRESETS], state="readonly", width=34)
        self.preset_box.pack(fill="x")
        self.preset_box.bind("<<ComboboxSelected>>", lambda e: self.load_preset(self.preset_box.current()))
        row = ttk.Frame(tools)
        row.pack(fill="x", pady=(10, 0))
        ttk.Button(row, text="Отменить (Ctrl+Z)", command=self.undo).pack(side="left", expand=True, fill="x")
        ttk.Button(row, text="Очистить поле",
                   command=lambda: self.load_preset(len(PRESETS) - 1)).pack(side="left", expand=True,
                                                                          fill="x", padx=(6, 0))

        # --- шаг 3: карточки с результатом
        cards = ttk.Frame(right)
        cards.pack(fill="x")
        self.card_p = self._card(cards, 0, "Вероятность безотказной работы P(t)", "#1a7f37")
        self.card_q = self._card(cards, 1, "Вероятность отказа Q(t)", "#c2410c")
        self.card_t = self._card(cards, 2, "Средняя наработка до отказа Tср", ACCENT_BLUE)
        self.summary = ttk.Label(right, text="", font=("Arial", 11), foreground="#1f3b73")
        self.summary.pack(anchor="w", pady=(6, 0))
        self.status = ttk.Label(right, text="", foreground="#b00020", wraplength=800, justify="left")
        self.status.pack(anchor="w")
        self.note = ttk.Label(right, text="", foreground="#666666", wraplength=800, justify="left")
        self.note.pack(anchor="w", pady=(0, 4))

        self.canvas = tk.Canvas(right, bg="white", height=380, highlightthickness=1,
                                highlightbackground="#c9cfda", takefocus=True)
        self.canvas.pack(fill="x")
        c = self.canvas
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Motion>", self.on_hover)
        c.bind("<Leave>", lambda e: self.set_hint(DEFAULT_HINT))
        c.bind("<Button-3>", self.on_right_click)
        if self.tk.call("tk", "windowingsystem") == "aqua":        # на macOS правая кнопка = Button-2
            c.bind("<Button-2>", self.on_right_click)
        c.bind("<Delete>", lambda e: self.delete_selected())
        c.bind("<BackSpace>", lambda e: self.delete_selected())
        c.bind("<Configure>", self.on_resize)

        nb = ttk.Notebook(right)
        nb.pack(fill="both", expand=True, pady=(8, 0))

        tab_res = ttk.Frame(nb)
        nb.add(tab_res, text="Подробный расчёт")
        self.report = tk.Text(tab_res, wrap="none", font=tkfont.nametofont("TkFixedFont"),
                              state="disabled", padx=8, pady=6, height=6, bg="white")
        ry = ttk.Scrollbar(tab_res, orient="vertical", command=self.report.yview)
        rx = ttk.Scrollbar(tab_res, orient="horizontal", command=self.report.xview)
        self.report.configure(yscrollcommand=ry.set, xscrollcommand=rx.set)
        rx.pack(side="bottom", fill="x")
        ry.pack(side="right", fill="y")
        self.report.pack(side="left", fill="both", expand=True)

        tab_plot = ttk.Frame(nb)
        nb.add(tab_plot, text="График P(t) и Q(t)")
        self.plot_canvas = tk.Canvas(tab_plot, bg="white", highlightthickness=0)
        self.plot_canvas.pack(fill="both", expand=True)
        self.plot_canvas.bind("<Configure>", lambda e: self.draw_plot())

    # ------------------------------------------------------------ приветствие
    def show_welcome(self):
        win = tk.Toplevel(self)
        win.title("Добро пожаловать")
        win.configure(bg="white")
        win.transient(self)
        win.resizable(False, False)

        def label(text, **kw):
            opts: dict[str, Any] = dict(bg="white", fg="#222222", justify="left", anchor="w", wraplength=560)
            opts.update(kw)
            widget = tk.Label(win, text=text, **opts)
            widget.pack(fill="x", padx=28)
            return widget

        tk.Frame(win, bg=ACCENT_BLUE, height=6).pack(fill="x")
        label("Здравствуйте!", font=("Arial", 22, "bold"), fg=ACCENT_BLUE, pady=0).pack_configure(pady=(16, 0))
        label("Добро пожаловать в калькулятор надёжности системы", font=("Arial", 12), fg="#555555")
        label("Что делает программа", font=("Arial", 12, "bold")).pack_configure(pady=(14, 2))
        label("Она считает, насколько надёжно будет работать система из 5 резервируемых элементов, "
              "соединённых последовательно и параллельно. Схему вы рисуете сами мышкой, "
              "а расчёт выполняется автоматически.", font=("Arial", 11))
        label("Что вы получите", font=("Arial", 12, "bold")).pack_configure(pady=(14, 2))
        label("• вероятность безотказной работы P(t) и вероятность отказа Q(t) за заданное время;\n"
              "• среднюю наработку до отказа Tср и интенсивность отказов системы;\n"
              "• график P(t), Q(t) и подробный расчёт по шагам.", font=("Arial", 11))
        label("Как пользоваться", font=("Arial", 12, "bold")).pack_configure(pady=(14, 2))
        label("1.  Введите интенсивность отказов λ — общую для всех элементов или свою для каждого "
              "(снимите флажок) — и время t.\n"
              "2.  Перетащите блоки Э1…Э5 в поле и соедините проводами: Вход → … → Выход. "
              "Блоки друг за другом — последовательное соединение, "
              "блоки-ветви рядом — параллельное.\n"
              "3.  Смотрите результат: он обновляется сразу при любом изменении.", font=("Arial", 11))
        label("Предполагается, что элементы независимы, отказы подчиняются экспоненциальному закону, "
              "а система невосстанавливаемая.", font=("Arial", 9), fg="#777777").pack_configure(pady=(12, 0))
        btn = ttk.Button(win, text="Начать работу", style="Accent.TButton", command=win.destroy)
        btn.pack(pady=18)
        win.bind("<Return>", lambda e: win.destroy())
        win.bind("<Escape>", lambda e: win.destroy())

        win.update_idletasks()
        x = self.winfo_rootx() + (self.winfo_width() - win.winfo_reqwidth()) // 2
        y = self.winfo_rooty() + (self.winfo_height() - win.winfo_reqheight()) // 3
        win.geometry(f"+{max(x, 0)}+{max(y, 0)}")
        try:
            win.wait_visibility()
            win.grab_set()
        except tk.TclError:
            pass
        btn.focus_set()
        self.wait_window(win)

    # ------------------------------------------------------ отмена действий
    def snapshot(self):
        return (dict(self.scheme.pos), set(self.scheme.edges))

    def push_undo(self):
        """Запоминает схему перед изменением. True, если снимок добавлен."""
        snap = self.snapshot()
        if self.history and self.history[-1] == snap:
            return False
        self.history.append(snap)
        del self.history[:-50]
        return True

    def undo(self):
        if not self.history:
            self.set_hint("Отменять пока нечего.")
            return
        self.scheme.pos, self.scheme.edges = self.history.pop()
        self.scheme.selected = None
        self.drag = None
        self.redraw()
        self.recalc()
        self.set_hint("Последнее действие отменено.")

    def set_hint(self, text):
        self.hint.configure(text=text)

    # --------------------------------------------------- мышь на поле схемы
    def on_resize(self, event):
        self.scheme.set_size(event.width, event.height)
        if not self._loaded and event.width > 300:                  # первая отрисовка: показать пример
            self._loaded = True
            self.preset_box.current(0)
            self.load_preset(0, undoable=False)
        else:
            self.redraw()

    def on_hover(self, event):
        if self.drag is not None:
            return
        sc = self.scheme
        hit = sc.hit(event.x, event.y)
        cursor, text = "arrow", DEFAULT_HINT
        if hit is not None:
            kind, ref = hit
            if kind == "palette":
                if ref in sc.pos:
                    text = f"Блок Э{ref} уже стоит в схеме."
                else:
                    cursor, text = "hand2", f"Перетащите блок Э{ref} в поле. Бросьте его на провод — встанет последовательно, на другой блок — параллельно."
            elif kind == "port":
                cursor, text = "crosshair", "Потяните отсюда, чтобы провести провод к другому блоку или к «Выход»."
            elif kind == "element":
                cursor, text = "fleur", f"Блок Э{ref}: перетащите, чтобы передвинуть. Правая кнопка мыши — удалить."
            elif kind == "wire":
                text = "Провод. Правая кнопка мыши — удалить. Бросьте сюда новый блок, и он встанет в разрыв."
        self.canvas.configure(cursor=cursor)
        self.set_hint(text)

    def on_press(self, event):
        self.canvas.focus_set()
        sc = self.scheme
        hit = sc.hit(event.x, event.y)
        self.drag = None
        sc.selected = None
        if hit is not None:
            kind, ref = hit
            if kind == "palette":
                if ref not in sc.pos:
                    self.drag = {"mode": "new", "num": ref, "xy": (event.x, event.y)}
                    self.set_hint("Отпустите на проводе — блок встанет последовательно, на другом блоке — "
                                  "параллельно, в пустом месте — просто встанет в поле.")
            elif kind == "port":
                self.drag = {"mode": "wire", "src": ref, "xy": (event.x, event.y)}
                self.set_hint("Отпустите на другом блоке или на «Выход» (зелёная рамка — можно соединить).")
            elif kind == "element":
                sc.selected = ref
                px, py = sc.pos[ref]
                self.drag = {"mode": "move", "num": ref, "dx": event.x - px, "dy": event.y - py,
                             "xy": (event.x, event.y), "pushed": self.push_undo()}
        self.redraw()

    def on_motion(self, event):
        if self.drag is None:
            return
        self.drag["xy"] = (event.x, event.y)
        if self.drag["mode"] == "move":
            self.scheme.move_to(self.drag["num"], event.x - self.drag["dx"], event.y - self.drag["dy"])
        self.redraw()

    def on_release(self, event):
        drag, self.drag = self.drag, None
        if drag is None:
            return
        sc = self.scheme
        if drag["mode"] == "new":
            if event.y > PALETTE_H:
                self.push_undo()
                how = sc.drop_new(drag["num"], event.x, event.y)
                sc.selected = drag["num"]
                self.set_hint({"series": f"Э{drag['num']} включён последовательно (в разрыв провода).",
                               "parallel": f"Э{drag['num']} включён параллельно.",
                               "free": f"Э{drag['num']} в поле. Теперь соедините его проводами."}.get(how or "", DEFAULT_HINT))
        elif drag["mode"] == "wire":
            target = sc.node_at(event.x, event.y)
            if target is not None and sc.can_connect(drag["src"], target):
                self.push_undo()
                sc.connect(drag["src"], target)
                self.set_hint("Провод проведён.")
            else:
                self.set_hint("Провод не проведён: отпускать нужно на другом блоке или на «Выход» "
                              "(назад и по кругу соединять нельзя).")
        elif drag["mode"] == "move":
            if drag.get("pushed") and self.history and self.history[-1] == self.snapshot():
                self.history.pop()                                  # блок не сдвинули
        self.redraw()
        self.recalc()

    def on_right_click(self, event):
        sc = self.scheme
        hit = sc.hit(event.x, event.y)
        if hit is None:
            return
        kind, ref = hit
        if kind == "wire":
            self.push_undo()
            sc.remove_edge(ref)
        elif kind == "element" or (kind == "port" and ref != IN):
            self.push_undo()
            sc.remove_element(ref)
        else:
            return
        self.drag = None
        self.redraw()
        self.recalc()

    def delete_selected(self):
        if self.scheme.selected is not None:
            self.push_undo()
            self.scheme.remove_element(self.scheme.selected)
            self.redraw()
            self.recalc()

    def load_preset(self, index, undoable=True):
        if undoable:
            self.push_undo()
        PRESETS[index][1](self.scheme)
        self.drag = None
        self.redraw()
        self.recalc()

    # ------------------------------------------------------ интенсивности отказов
    def apply_same_state(self):
        """Флажок «одинаковая λ»: доступно либо общее поле, либо поля элементов."""
        same = self.same_var.get()
        self.lam_entry.configure(state="normal" if same else "disabled")
        for entry in self.elem_entries.values():
            entry.configure(state="disabled" if same else "normal")

    def on_same_toggle(self):
        self.apply_same_state()
        self.on_lam_change()
        self.set_hint("Одна λ для всех элементов." if self.same_var.get()
                      else "Теперь у каждого элемента своя λ: впишите значения в поля Э1…Э5.")

    def on_lam_change(self):
        if self._syncing:
            return
        if self.same_var.get():                              # общая λ копируется в поля элементов
            self._syncing = True
            for var in self.elem_vars.values():
                var.set(self.lam_var.get())
            self._syncing = False
        self.redraw()
        self.recalc()

    def read_lambdas(self, nums):
        """λ для элементов nums -> ({номер: λ}, текст ошибки)."""
        if self.same_var.get():
            lam = parse_num(self.lam_var.get())
            if lam is None or lam <= 0:
                return None, "Введите λ положительным числом, например 4.1e-5 или 0.000041."
            return {n: lam for n in nums}, ""
        result = {}
        for n in nums:
            lam = parse_num(self.elem_vars[n].get())
            if lam is None or lam <= 0:
                return None, f"Введите λ для Э{n} положительным числом, например 4.1e-5."
            result[n] = lam
        return result, ""

    def captions(self):
        """Подписи λ под блоками (только когда у элементов разные λ)."""
        if self.same_var.get():
            return None
        caps = {}
        for n in self.scheme.pos:
            lam = parse_num(self.elem_vars[n].get())
            caps[n] = "λ = ?" if lam is None or lam <= 0 else "λ = " + fmt_sci(lam)
        return caps

    # ------------------------------------------------------------------ расчёт
    def recalc(self):
        sc = self.scheme
        useful = sc.useful()
        idle = [n for n in sorted(sc.pos) if n not in useful]
        note = ""
        if idle and useful:
            note = ("Не участвуют в расчёте (не лежат на пути Вход → Выход): "
                    + ", ".join(f"Э{n}" for n in idle) + ".")

        t = parse_num(self.t_var.get())
        lams = None
        if self.same_var.get() and self.read_lambdas([])[0] is None:
            err = self.read_lambdas([])[1]
        elif t is None or t < 0:
            err = "Введите время t неотрицательным числом, например 990."
        elif not sc.pos:
            err = "Схема пока пуста: перетащите блоки из палитры в поле и соедините их проводами."
        elif not useful:
            err = NO_PATH_HINT
        else:
            lams, err = self.read_lambdas(useful)
        self.status.configure(text=err)
        self.note.configure(text=note)

        if err:
            self.analysis = None
            for card in (self.card_p, self.card_q, self.card_t):
                card.configure(text="—")
            self.summary.configure(text="")
            self.set_report("")
            self.draw_plot()
            return

        assert lams is not None and t is not None
        self.analysis = Analysis(useful, sc.analysis_edges(), lams, t)
        an = self.analysis
        self.card_p.configure(text=fmt_p(an.P))
        self.card_q.configure(text=fmt_p(an.Q))
        self.card_t.configure(text=f"{fmt_hours(an.Tcp)} ч")
        self.summary.configure(
            text=f"С вероятностью {fmt_percent(an.P)} система проработает {fmt_num(t)} ч без отказа.")
        self.set_report(build_report(an))
        self.draw_plot()

    def set_report(self, text):
        self.report.configure(state="normal")
        self.report.delete("1.0", "end")
        self.report.insert("1.0", text)
        self.report.configure(state="disabled")

    def redraw(self):
        self.canvas.delete("all")
        draw_primitives(self.canvas, scheme_primitives(self.scheme, self.drag, self.captions()))

    def draw_plot(self):
        canvas = self.plot_canvas
        canvas.delete("all")
        if self.analysis is None:
            return
        w, h = canvas.winfo_width(), canvas.winfo_height()
        if w < 200 or h < 150:
            return
        draw_primitives(canvas, plot_primitives(self.analysis, w, h))


if __name__ == "__main__":
    try:                                     # чёткий текст на HiDPI-экранах Windows
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    App().mainloop()
