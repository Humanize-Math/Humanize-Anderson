import Critical.ContactCell
import Critical.JointCertificate

/-! The local estimates apply simultaneously to all Bernoulli
parameters. Only activations for the current layer are needed. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  (T : UnitTorusOperator) (f : UnitTorusL2) {δ K : ℝ} (o : ActiveRadius δ N)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

open Collar.Node Trajectory.FirstContact

theorem contact_layer (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (basis : m.ReadyBasis φ L B) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (hT : HeatProfile T) (hf : unitTorusL2Conjugation f = f)
    (hfloor : (micro L B i/2)⁻¹*((coupling i.strength i.ε)^5)⁻¹ ≤ Real.exp (5*n))
    (ho : o.w^2 = r.t (j+1))
    (hs' : SmallBounds (4*q.R) uniformCost q.δ n)
    (hc : Large (4*q.R) uniformCost q.δ n) (hN : 1 ≤ N) (hon : o.n ≤ 2*N)
    (hC : 11*scoreCost f uniformCost q.δ n (coupling i.strength i.ε)*Node.overlap q.R N*
      (((coupling i.strength i.ε)^5)⁻¹)^2 ≤ K*N^K)
    (C : Constants m (enlarge (m.separation φ L B))) (htune : C.tuned n)
    (hcount : ((r.tiles j).n:ℝ) ≤ Real.exp (5*o.n))
    (hr : ∀ {p₀ : ℝ}, p₀ ∈ Set.Icc (0:ℝ) 1 → ∀ {t : Fin (r.tiles j).n}
      (z : Parametrization (m.pairLaw W φ i r j t n p₀)),
      z.ν.real (m.rejected W φ i r B j z) ≤ Real.exp (-179*N))
    (ha : ∀ t, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j t) ≤ o.p) :
    ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∃ b : Cell (maskedScore (normalProduct (Seed.product P))
      (m.live W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j)
      T (coupling i.strength i.ε) f) p₀ f (coupling i.strength i.ε) K δ N, b.P = T := by
  intro p₀ hp
  refine m.contact_cell W φ i r c _ _ hn j hp T f o hT hg.rate.first hj hg.rate.large
    (zero_lt_one.trans_le hN) hC hcount ha ?_
  intro t
  obtain ⟨z,⟨π,hπ,hz,he⟩,h₀,hL,_,hx⟩ := m.joint_certificate W φ i r c hn j hG hl hb hg
    basis hk hm hj C htune hp t
  exact m.contact_trial W φ i r c hn j t hp hG T f o z hl hb hg basis.spread hk hm hj hd
    hT hf hfloor ho hs' hc hN hon π hπ hz he h₀ hL (hr hp z) hx

end Critical.Shield.Method
