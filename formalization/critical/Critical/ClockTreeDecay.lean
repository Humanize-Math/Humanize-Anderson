import Critical.ClockTreeTips

/-! The six heat-tree branches have a scale-independent exponential off-diagonal bound. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


open Trajectory.FirstContact
variable {κ A D' E : ℝ} {w : ℝ}
local notation "r" => Real.exp x


theorem span_bound (p : Vertices) (q i j : Fin 3)
    (hc : ∀ l, l = q ∨ l = i ∨ l = j) (u v : Tip) :
    dist (p u) (p v) ≤ 2*(separation p q false i + separation p q true j +
      dist (p (q,false)) (p (q,true))) := by
  let a := p (q,false)
  let b := p (q,true)
  have he (l : Fin 3) (e d : Bool) : dist (p (q,d)) (p (l,e)) ≤ separation p q d l := by
    cases e
    · exact le_add_of_nonneg_right dist_nonneg
    · exact le_add_of_nonneg_left dist_nonneg
  have hh (t : Tip) : dist a (p t) ≤ separation p q false i + separation p q true j + dist a b := by
    obtain ⟨l,e⟩ := t
    have hi := separation_nonneg p q false i
    have hj := separation_nonneg p q true j
    have hd := dist_nonneg (x := a) (y := b)
    rcases hc l with rfl|rfl|rfl
    · cases e
      · exact le_trans (dist_self a).le (by positivity)
      · exact le_add_of_nonneg_left (add_nonneg hi hj)
    · exact (he _ _ _).trans ((le_add_of_nonneg_right hj).trans (le_add_of_nonneg_right hd))
    · exact (dist_triangle a b _).trans (by
        rw [add_comm]
        exact add_le_add (le_trans (he _ _ _) (le_add_of_nonneg_left hi)) le_rfl)
  rw [two_mul]
  exact (dist_triangle (p u) a (p v)).trans
    (add_le_add ((dist_comm _ _).le.trans (hh u)) (hh v))

theorem branch_decay (hk : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {x A C : ℝ}, HeatBound x (2*κ) A → Real.exp x ≤ 1 →
      Spatial.Smooth (Real.exp x) κ C →
      ∀ (z : Record.Box) (p : Vertices) (q i j : Fin 3), (∀ l, l = q ∨ l = i ∨ l = j) →
      ∀ u v : Tip, ‖branch (Mass.green (HeatVectors.a z) (radiusTime x)) x p q i j‖ ≤
        B*A^6/(Real.exp x)^18 * Real.exp (-(κ/3*(dist (p u) (p v)/Real.exp x))) := by
  obtain ⟨B,hB,h⟩ := tips hk
  refine ⟨2*B^2*Real.exp κ,by positivity,?_⟩
  intro x A C ha hu hs z p q i j hc u v
  let a := p (q,false)
  let b := p (q,true)
  let w := Real.exp x
  let ψ := Decay.radial a w κ
  have hw : 0 < w := Real.exp_pos _
  have hA := zero_le_one.trans ha.large
  have hl := h ha p q i false (-ψ) (E:=κ) (Contact.radial_left hw hu hk
    (by linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four hk.le,hk]) a)
  have hr := h ha p q j true ψ (E:=-(2*κ/3)*(dist a b/w)) (Contact.radial_right hw hu hk
    (by linarith only [hk]) a b)
  have hm := hs.free z.cube (Mass.pos x) le_rfl a (tip x p q true {j})
  refine (Contact.inner_weight ψ _ _).trans ?_
  refine (mul_le_mul hl (hm.trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg zero_lt_two.le (Mass.pos _).le))) (norm_nonneg _) (by positivity)).trans ?_
  have he : κ-κ*(separation p q false i/w) + (-(2*κ/3)*(dist a b/w)-κ*(separation p q true j/w)) ≤
      κ + -(κ/3*(dist (p u) (p v)/w)) := by
    unfold a b
    have h₁ := mul_le_mul_of_nonneg_left (span_bound p q i j hc u v) (div_pos hk hw).le
    have h₂ := mul_le_mul_of_nonneg_left (separation_nonneg p q false i) (div_pos hk hw).le
    have h₃ := mul_le_mul_of_nonneg_left (separation_nonneg p q true j) (div_pos hk hw).le
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  have h₀ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0 ≤ 2*B^2*A^6/w^18 by positivity)
  rw [Real.exp_add,Real.exp_add] at h₀
  unfold w a b at h₀
  unfold w a b radiusTime
  convert h₀ using 1 <;> field_simp <;> ring

end Triple
end Critical.TwoLoop.Physical.Character

