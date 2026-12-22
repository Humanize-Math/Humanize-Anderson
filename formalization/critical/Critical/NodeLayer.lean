import Critical.NodeCell
import Critical.JointCertificate

/-! All Bernoulli parameters and all pairs of positive grid nodes
use the same activation radius at a given layer. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β n L B : ℝ} {q : Plan β}
  (m : Method q.setup) {m₀ : ℕ} (r : Mesh q.setup (scale m₀) (micro L B i))
  (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {c₀ : ℝ} (e : Schedule c₀) (u v : ℕ) {rr : Rates e.budget} (p : Activation rr)
  (o : ActiveRadius e.β (scale m₀))


open Collar.Node

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem node_layer (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ (scale m₀) i n L B)
    (basis : m.ReadyBasis φ L B) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (ht : Small e m₀) (h₁ : u ∈ Finset.range e.n) (hv : v ∈ Finset.range e.n)
    (hu : r.t (j+1) ≤ (e.d m₀)^2) (ho : o.w^2 = r.t (j+1))
    (hf : multiplier uniformCost q.δ*n^58 ≤ (Node.overlap q.R (scale m₀))⁻¹*(scale m₀)^p.p)
    (hc : Large (4*q.R) uniformCost q.δ n)
    (hN : 1 ≤ scale m₀) (hK : p.K ≤ 6) (hC : 704 ≤ p.C) (hon : o.n ≤ 2*scale m₀)
    (C : Constants m (enlarge (m.separation φ L B))) (htune : C.tuned n)
    (hcount : ((r.tiles j).n:ℝ) ≤ Real.exp (5*o.n))
    (hr : ∀ {p₀ : ℝ}, p₀ ∈ Set.Icc (0:ℝ) 1 → ∀ {t : Fin (r.tiles j).n}
      (z : Parametrization (m.pairLaw W φ i r j t n p₀)),
      z.ν.real (m.rejected W φ i r B j z) ≤ Real.exp (-179*scale m₀))
    (ha : ∀ t, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j t) ≤ o.p) :
    ∀ p₀ ∈ Set.Icc (0:ℝ) 1, Nonempty (MaskedCell p m₀ o
      (m.actualMean W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j e m₀ u v) p₀) := by
  intro p₀ hp
  refine m.node_cell W φ i r c _ _ hn j hp e u v p o ht h₁ hj hg.rate.large hC hcount ha ?_
  intro t
  obtain ⟨z,⟨π,hπ,hz,he⟩,h₀,hL,_,hx⟩ := m.joint_certificate W φ i r c hn j hG hl hb hg
    basis hk hm hj C htune hp t
  exact m.trial W φ i r c hn j t hp hG e m₀ u v o z hl hb hg basis.spread hk hm hj hd ht hv hu
    ho hf hc hN rfl hK hon π hπ hz he h₀ hL (hr hp z) hx

end Critical.Shield.Method
