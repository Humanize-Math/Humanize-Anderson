import Critical.CollarCore
import Critical.CollarPlateau
import Critical.CollarGauge

/-! Local energy geometry from four smooth scalar cutoffs, a
finite propagation bound, and one weighted IMS budget. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {q : Radius} {E : Set UnitTorus} {k D : ℝ}

/-- χ is the exterior cutoff. θ covers its transition, and τ is one
on the support of θ enlarged by one unit of propagation. -/
structure Layout (q : Radius) (k : ℝ) where
  χ : Shape k
  η : Shape k
  θ : Shape k
  τ : Shape k
  split : ∀ x, χ.θ x^2 + η.θ x^2 = 1
  switch : Switch χ q
  band : Band θ q
  inner : ∀ x, q x < 1 → θ.θ x = 0
  outer : ∀ x, 6 < q x → θ.θ x = 0
  full : ∀ x, q x < 7 → τ.θ x = 1
  endpt : ∀ x, 8 < q x → τ.θ x = 0

def Propagation (A : Readout.Hamiltonian) (q : Radius) : Prop :=
  ∀ a b, a+1 ≤ b → Separate A q a b

def Allowance (A : Readout.Hamiltonian) (t k D : ℝ) :=
  ∀ p : Shape k, Regular A p.cut t D

namespace Layout
variable (s : Layout q k) (p : Plateau P q E) (hp : ‖P‖ ≤ 1) (hd : 0 ≤ D)
  (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
  (hr : Propagation A q) (hm : Allowance A t k D) (hg : Positive (boost A t))
  
def localZone : Zone A P t (D+3) :=
  (hm s.θ).zone hd hs
    (s.θ.absorb s.τ fun x => (le_or_gt (q x) 6).elim
      (fun h => Or.inr (s.full x (by linarith))) (fun h => Or.inl (s.outer x h)))
    (on_plateau s.outer s.full (hr 6 7 (by norm_num)))
    (p.supported s.τ s.endpt) hp (p.supported s.θ (fun x hx => s.outer x (by linarith)))

def geometry : Geometry A P t (D+3) (Real.sqrt (1+2*D)) where
  zone := s.localZone p hp hd hs hr hm
  ext := s.χ.cut
  square u := s.θ.self u (s.θ.cut u)
  compatible := p.compatible s.θ
  multiplier := (hm s.χ).multiplier (hm s.η) hd s.χ.self s.η.self (square_sum s.χ s.η s.split) hg
  support := local_comm s.switch s.band hg
    ((hr 2 3 (by norm_num)).shift (by norm_num) t) ((hr 4 5 (by norm_num)).shift (by norm_num) t)
  self := s.χ.self
  inside := p.inside s.χ (fun x hx => s.switch.2 x (by linarith))
  outside := p.outside s.χ

theorem same (he : ∀ u : UnitTorusDomain, High q 1 u → B u = A u) :
    (s.geometry p hp hd hs hr hm hg).Same B :=
  ⟨fun u => he _ (s.θ.high s.inner u),fun u => he _ (s.χ.high
    (fun x hx => s.switch.1 x (by linarith)) u)⟩

end Layout

theorem allowance {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8))
    (href : b.ref.D = (matrixKinetic G hG).D) {w : ℝ} (hw : 0 < w)
    (hv : Decay.Prepared (b.V ω) w D) (hd : 0 ≤ D)
    (hk : 0 ≤ k) (hc : 4*k*w ≤ 1) :
    Allowance (b.A ω) (w^2) k (4*(6+D)) := by
  intro p u
  have he := regular b ω hG href hv hd (p.gauge hk) hc p.as_weight p.contract u
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
    (by linarith only [hc,mul_nonneg hk hw.le]))

end Critical.Collar
