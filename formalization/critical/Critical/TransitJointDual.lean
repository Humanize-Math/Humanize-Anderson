import Critical.TransitJointCoupled

/-! Reconstruction of the two-scale comparison from the four mode
estimates. The upper weight has to be rescaled by a factor of two. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitJointDualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath

variable {rates : Contact.Rates} {u : ℝ}

variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

variable {R U : ℝ}


open Trajectory.Body.Link Gauge

def DualModes (J u U κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∃ᶠ R : ℝ in atTop, ∃ᶠ T : ℝ in atTop,
  ∃ A δ γ D ξ : ℝ, 1 ≤ A ∧ 0 < δ ∧ 24*κ ≤ γ ∧ 0 < D ∧
    2*ξ+δ < 1/2 ∧ δ < 1 ∧ Ample (A/2) ∧ D ≤ (A/2)/4 ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
        let w := v.record t.1 ((v.plan t.1).base + t.1.width*a)
        let y := v.record t.2 ((v.plan t.2).base + t.2.width*a')
        FourModes W φ m B R T w y j A δ γ D ξ

variable {p f A z} {κ C γ : ℝ}

theorem close_scales (hκ : 0 < κ) (hγ : 24*κ ≤ γ) :
    ∀ᶠ j in atTop, ∀ {w y : Record.Box} {l : ℕ}, j ≤ l → l ≤ j+1 →
    Secant.weight (scale j) (firstChange l w y) (secondChange w y) ≤ Real.exp (-γ*scale j/2) →
    FastClose κ l w y := by
  filter_upwards [(scale_exp_tendsto (show 0 < 6*κ by positivity)).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj
  intro w y l _ hu h
  have hn := scale_pos j
  have he : scale l ≤ 2*scale j := by
    rw [mul_comm,← scale_succ]
    exact scale_mono hu
  refine le_trans (b := 2*Real.exp (-γ*scale j/2)) ?_ ?_
  · unfold Secant.weight at *
    linarith only [h,abs_nonneg (firstChange l w y),
      mul_le_mul_of_nonneg_right he (norm_nonneg (secondChange w y))]
  have hh : Real.exp (-γ*scale j/2) ≤ Real.exp (-(6*κ)*scale j) *
      Real.exp (-(3*κ)*scale l) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hγ hn.le,mul_le_mul_of_nonneg_left he hκ.le]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hj])

theorem DualModes.product {a₀ : ℕ → Record.Box → Record.Box → ℝ}
    (h : p.DualModes f A z J u U κ) (hκ : 0 < κ)
    (hC : 0 < C) (hρ : 0 < ρ) (hs : 20*ρ ≤ 1)
    (hc : ∀ᶠ j in atTop, p.Coupled f A z J u U κ C ρ a₀ j) :
    (p.installed f A z J).ProductModes φ W d B s m J (4*(2*b.B)) u U a₀ := by
  refine h.mono fun R hR => hR.mono ?_
  rintro T ⟨K,δ,γ,D,ξ,hK,hδ,hγ,hD,hξ,hδ',ha,hd,hm⟩
  refine ⟨K,δ,γ,C,ρ,D,ξ,hK,hδ,by linarith only [hκ,hγ],hC,hρ,hs,hD,hξ,hδ',ha,hd,?_⟩
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp hc
  filter_upwards [hm,hc,eventually_gt_atTop k₀,close_scales hκ hγ] with j hj hi hk hclose
  cases j with
  | zero => omega
  | succ n =>
    filter_upwards [hj,hi,h₀ n (Nat.le_of_lt_succ hk)] with t h₁ h₂ h₃
    intro a a' ha ha' w y
    refine ⟨h₁ a a' ha ha',?_,?_⟩
    · intro he
      obtain ⟨hl,hu,_⟩ := h₂ a a' ha ha'
        (hclose (Nat.le_succ (n+1)) le_rfl he)
      exact ⟨hl,hu (n+1) le_rfl (Nat.le_succ _)⟩
    intro he
    obtain ⟨_,hu,hr⟩ := h₃ a a' ha ha'
      (hclose le_rfl (Nat.le_succ (n+1)) he)
    have ht := hu (n+1) (Nat.le_succ _) le_rfl
    exact ⟨ht.1,hr ht.1,ht⟩

end Batch
end Critical.Shield.Method.Vary
