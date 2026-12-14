import Mathlib

open SimpleGraph

structure CubicMultigraph (n : ℕ) where
  edgeCount : ℕ
  endpoints : Fin edgeCount → Sym2 (Fin n)

def mgLoopless {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ e, ¬ (G.endpoints e).IsDiag

def mgDegree {n : ℕ} (G : CubicMultigraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => v ∈ G.endpoints e)).card

def mgCubic {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ v, mgDegree G v = 3

def mgMatching {n : ℕ} (G : CubicMultigraph n)
    (M : Finset (Fin G.edgeCount)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ G.endpoints e → v ∈ G.endpoints f → e = f

def mgRetainedDegree {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => e ∉ deleted ∧ v ∈ G.endpoints e).card

structure MultigraphRoute {n : ℕ} (G : CubicMultigraph n) where
  length : ℕ
  positive : 0 < length
  vertex : Fin (length + 1) → Fin n
  edge : Fin length → Fin G.edgeCount
  follows : ∀ i, G.endpoints (edge i) = s(vertex i.castSucc, vertex i.succ)

structure DegreeTwoReduction {n m : ℕ} (G : CubicMultigraph n)
    (D : Finset (Fin G.edgeCount)) (H : CubicMultigraph m) where
  retainedVertex : Fin m ≃ {v : Fin n // mgRetainedDegree G D v = 3}
  route : Fin H.edgeCount → MultigraphRoute G
  endpointsAgree : ∀ e,
    Sym2.map (fun v => (retainedVertex v).val) (H.endpoints e) =
      s((route e).vertex 0, (route e).vertex (Fin.last (route e).length))
  internalDegree : ∀ (e : Fin H.edgeCount) (i : Fin ((route e).length + 1)),
    i.val ≠ 0 → i.val ≠ (route e).length → mgRetainedDegree G D ((route e).vertex i) = 2
  usesRetainedEdges : ∀ e i, (route e).edge i ∉ D
  partition : ∀ e ∉ D, ∃! position : Σ j : Fin H.edgeCount, Fin (route j).length,
    (route position.1).edge position.2 = e

def mgShortcut {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (reduction : DegreeTwoReduction G D H) (e : Fin H.edgeCount) : Prop :=
  2 ≤ (reduction.route e).length

def mgRouteContains {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (reduction : DegreeTwoReduction G D H) (e : Fin H.edgeCount) (f : Fin G.edgeCount) : Prop :=
  ∃ i : Fin (reduction.route e).length, (reduction.route e).edge i = f

def mgRetainedGraph {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (G.endpoints '' {e | e ∉ deleted})

def mgAdmissible {n : ℕ} (G : CubicMultigraph n)
    (P M : Finset (Fin G.edgeCount)) : Prop :=
  mgMatching G M ∧ Disjoint P M ∧ (mgRetainedGraph G M).Connected ∧
    ∀ e ∉ M, (mgRetainedGraph G (insert e M)).Connected

def multigraphMatchingLift {n m : ℕ} (G : CubicMultigraph n) (H : CubicMultigraph m)
    (F : Finset (Fin G.edgeCount)) (P : Finset (Fin H.edgeCount)) (r : ℕ) : Prop :=
  n = m + 2 * r ∧
    ∀ N : Finset (Fin H.edgeCount), mgAdmissible H P N →
      ∃ M : Finset (Fin G.edgeCount), mgAdmissible G F M ∧ M.card = N.card + r

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (G : CubicMultigraph n) (H : CubicMultigraph m),
    mgLoopless G → mgCubic G → mgLoopless H → mgCubic H →
    ∀ (F D : Finset (Fin G.edgeCount)), mgMatching G D → Disjoint F D →
      ∀ reduction : DegreeTwoReduction G D H,
      ∀ P : Finset (Fin H.edgeCount),
        (∀ e, e ∈ P ↔ mgShortcut reduction e ∨ ∃ f ∈ F, mgRouteContains reduction e f) →
        multigraphMatchingLift G H F P D.card
