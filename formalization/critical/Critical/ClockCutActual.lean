import Critical.ClockCutMovement

/-! Four-point circuits associated to actual retained trajectories. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix






namespace Angular
open Alarm.Mass.Force.Mean PairPath




open Tree



local notation "K₀" => (|rates.L| *(2*Real.pi)^2)

theorem observed_circuit (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ (r : b.Retained) (z : Record.Box), b.p.a = HeatVectors.a z →
      matrixCube z.matrix (1/32) → 1/2 ≤ Real.sqrt z.matrix.det →
      FourPoint.Circuit μ₀ (fun j => r.field j ∘ r.restrictArc j) r.logRadius r.k z.matrix
        (C*tiny N^1755) (D*tiny N^1262) (651*tiny N^2500) := by
  have hk : 0 ≤ K₀ := by positivity
  obtain ⟨Q,_,hQ,_,hv⟩ := velocity (P:=P)
  obtain ⟨C,D,hC,hD,hΔ⟩ := load (scope:=scope) h hb d
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  have hK := q.setup.loss.pos
  have hbulk : 0 ≤ FourPoint.bulk K₀ q.setup.loss.K C Q := by unfold FourPoint.bulk;positivity
  have hstrip : 0 ≤ FourPoint.strip K₀ D := by unfold FourPoint.strip;positivity
  refine ⟨_,_,hbulk,hstrip,?_⟩
  filter_upwards [slot_powers (scope:=scope) h hb d,h.profile_uniform (scope:=scope) hb d,
    hs.eventually (eventually_ge_atTop (2*Real.pi)),hΔ,fifth (scope:=scope) h hb d,
    h.many_jump (scope:=scope) d (le_refl 2) (by decide),
    h.many_jump (scope:=scope) d (by decide : 2 ≤ 4) (by decide),
    balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta,
    eventually_ge_atTop K₀,eventually_ge_atTop (128:ℝ)] with N hu he hπ hΔ h₅ h₂ h₄ hc hK₀ hN
  intro b hlen ht r z hz hG hg
  subst N
  have hn : 1 ≤ b.p.i.length := by linarith only [hN]
  have hw := hu b rfl ht r
  have hq := he b le_rfl ht r
  have ho := ht.1.origin
  have hclock := (hc b rfl ho r).2
  have hl {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :=
    r.small_radii ho hπ hj ht
  have hp := tiny_pos b.p.i.length_pos
  have hj {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      Inputs (r.field j t) (r.velocity j t) (HeatVectors.a z) t := by
    rw [← hz]; exact r.inputs ho hj ht
  have hq' {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      PairHeat.charge μ₀ (r.field j t) ≤ 1 :=
    (hq j hj t ht).2.trans ((div_le_one b.p.i.length_pos).mpr hK₀)
  have hR {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      TwoLoop.Quadrature.Rule z.matrix (radiusTime t) b.p.i.length⁻¹ :=
    ⟨by linarith only [hg],hG,z.symm,Mass.pos t,inv_pos.mpr b.p.i.length_pos,
     by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hN,
     (hclock j hj t ht).1⟩
  refine ⟨z.cube,⟨by positivity,by positivity,by positivity⟩,
    r.ordered,fun j he => (r.actual_segment ho he).value,?_,?_,?_⟩
  · intro k l
    have hx := left_mem_Icc.mpr (r.ordered 0 (Nat.zero_le _))
    rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hx]
    have hi := hj (Nat.zero_le _) hx
    have hf := four_load hi (r.stationary ho d.moving (Nat.zero_le _) hx)
      (hw 0 (Nat.zero_le _) _ hx).fourth
    have h₀ := (hq 0 (Nat.zero_le _) _ hx).2
    rw [div_eq_mul_inv,← tiny_512 b.p.i.length_pos] at h₀
    exact (FourPoint.initial_cost hi (Real.exp_le_one_iff.mp (hl (Nat.zero_le _) hx).1)
      (hR (Nat.zero_le _) hx) h₀ hf k l).trans (mul_le_mul_of_nonneg_right
        (FourPoint.strip_initial hk hD hp (tiny_small hn)) (sq_nonneg _))
  · intro j hje t hx k l
    have hh := Ioo_subset_Icc_self hx
    obtain ⟨h₁,h₂⟩ := hl hje hh
    have hi := hj hje hh
    have hr := real_field ho hje hh
    have hsta := r.stationary ho d.moving hje hh
    have hp' := (hv hn ((r.before hje).trans hh.1) h₁ h₂ hi hr hsta (hw j hje _ hh)).1
    have hm := FourPoint.derivative_cost (d:=b.p.i.length⁻¹) (B:=Q*tiny b.p.i.length^988) (μ:=μ₀) (z:=z)
      (r.actual_segment ho hje) hx
    simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hh] at hm
    obtain ⟨v,hv,hv'⟩ := hm hi hsta hr (hR hje hh) hg (Real.exp_le_one_iff.mp h₁) hp' k l
    exact ⟨_,hv,hv'.trans (movement hi hsta hk hC hD hQ hn (hclock _ hje _ hh).2
      (hq _ hje _ hh).2 (hw _ hje _ hh) (h₅ b rfl ht r j hje t hh)
      (hΔ b rfl ht r z hz j hje t hh))⟩
  · intro j hje t k l
    have h₁ := r.incoming hje
    have h₀ := r.outgoing hje
    simp only [t,Function.comp_apply,Visit.Retained.restrictArc,fixTime_same h₁,fixTime_same h₀]
    exact FourPoint.jump_cost (hj hje h₀) (hj hje.le h₁) (Real.exp_le_one_iff.mp (hl hje.le h₁).1)
      (hR hje h₀) (hq' hje h₀) (hq' hje.le h₁) (h₂ b rfl ht r j hje) (h₄ b rfl ht r j hje) k l

end Angular
end Critical.Shield.Method

