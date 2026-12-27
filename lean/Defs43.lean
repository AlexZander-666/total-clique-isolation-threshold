import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The two thresholds for total clique isolation

We use Mathlib's finite cliques, ordinary walk connectivity, induced deletion of a
vertex, and deletion of a singleton set of undirected edges. The lower bound is
uniform in the finite vertex type. The existential claims permit any small type.
-/

open SimpleGraph Finset
namespace Isolation43

variable {V : Type*}

/-- Membership of x in the closed neighbourhood of v. -/
def Near (G : SimpleGraph V) (v x : V) : Prop := x = v ∨ G.Adj v x

/-- Each chosen point has a chosen neighbour. Every k-clique meets the closed
neighbourhood of the chosen set. The empty set is permitted. -/
def Total (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  (∀ x ∈ D, ∃ y ∈ D, G.Adj x y) ∧
  ∀ W : Finset V, G.IsNClique k W → ∃ d ∈ D, ∃ w ∈ W, Near G d w

/-- The minimum size, used on graphs admitting a total isolating set. -/
noncomputable def iota (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, Total G k D ∧ D.card = n}

/-- Each edge may use its own witness. -/
def Remote (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v →
    ∃ W : Finset V, G.IsNClique k W ∧ ∀ w ∈ W, ¬ Near G u w ∧ ¬ Near G v w

/-- The first graph class in the question. -/
def VertexOK (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ p : V, (G.induce {v | v ≠ p}).Connected

/-- The second graph class in the question. -/
def EdgeOK (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃u v⦄, G.Adj u v → (G.deleteEdges {s(u, v)}).Connected

/-- Orders in the original domain, including the strict lower cutoff. -/
def Orders (classOf : {U : Type} → SimpleGraph U → Prop) (k : ℕ) : Set ℕ :=
  {n | k + 2 < n ∧ ∃ (U : Type) (_ : Fintype U) (G : SimpleGraph U),
    Fintype.card U = n ∧ classOf G ∧ 3 ≤ iota G k}

/-- The proposed answer, including the exceptional k = 3. -/
def bound (k : ℕ) : ℕ := min (3 * k) (2 * k + 4)

/-- A specification for the pair of least orders. -/
def Target (k : ℕ) : Prop :=
  IsLeast (Orders VertexOK k) (bound k) ∧ IsLeast (Orders EdgeOK k) (bound k)

end Isolation43
