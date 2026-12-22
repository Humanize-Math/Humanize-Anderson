import Critical.TransitArcGreenInside
import Critical.CollarAnnulus

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenShapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L K : ℝ} {f k : UnitTorusL2}
  {u v : UnitTorusDomain}


variable {q : Radius} {E : Set UnitTorus} {D : ℝ} {a b : ℝ}


variable {G : Readout.Hamiltonian}

theorem Layout.inner_geometry (s : Layout q L) (p : Plateau P q E) (hp : ‖P‖ ≤ 1) (hd : 0 ≤ D)
    (hi : Inside A B q)
    (ha : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hb : ∀ u v : UnitTorusDomain, ⟪B u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ)
    (hr : Propagation B q) (hm : Allowance B t L D) (hg : Positive (boost A t))
    (he : ∀ u : UnitTorusDomain, High q 1 u → G u = A u) :
    ∃ d : Geometry A P t (D+3) (Real.sqrt (1+2*D)), d.Same G := by
  have ht := hi.interior ha hb s.θ (fun x hx => s.outer x (by linarith)) (hm s.θ)
  have hc := hi.exterior ha hb s.χ (fun x hx => s.switch.2 x (by linarith)) (hm s.χ)
  have hη := hi.interior ha hb s.η (fun x hx => by
    have hu := s.split x
    rw [s.switch.2 x (by linarith only [hx]),one_pow] at hu
    exact sq_eq_zero_iff.mp (by linarith only [hu])) (hm s.η)
  let z : Zone A P t (D+3) := ht.zone hd ha
    (s.θ.absorb s.τ fun x => (le_or_gt (q x) 6).elim
      (fun h => Or.inr (s.full x (by linarith))) (fun h => Or.inl (s.outer x h)))
    (on_plateau s.outer s.full (hi.separate hr (by norm_num) (by norm_num)))
    (p.supported s.τ s.endpt) hp (p.supported s.θ (fun x hx => s.outer x (by linarith)))
  let d : Geometry A P t (D+3) (Real.sqrt (1+2*D)) := {
    zone := z
    ext := s.χ.cut
    square := fun u => s.θ.self u (s.θ.cut u)
    compatible := p.compatible s.θ
    multiplier := hc.multiplier hη hd s.χ.self s.η.self (square_sum s.χ s.η s.split) hg
    support := local_comm s.switch s.band hg
      ((hi.separate (a:=2) (b:=3) hr (by norm_num) (by norm_num)).shift (by norm_num) t)
      ((hi.separate (a:=4) (b:=5) hr (by norm_num) (by norm_num)).shift (by norm_num) t)
    self := s.χ.self
    inside := p.inside s.χ (fun x hx => s.switch.2 x (by linarith))
    outside := p.outside s.χ }
  exact ⟨d,fun u => he _ (s.θ.high s.inner u),fun u => he _ (s.χ.high
    (fun x hx => s.switch.1 x (by linarith)) u)⟩

end Critical.Collar
