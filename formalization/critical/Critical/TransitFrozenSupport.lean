import Critical.TransitFrozenBase
import Critical.TransitHeatInsert
import Critical.TransitEndVacancy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenSupportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

variable {f : UnitTorusL2} {x : UnitTorus} {R τ : ℝ} {i : ℕ} {hτ : 0 < τ}

theorem frozen_patch_support
    (h : s.Room w) (z : ℕ → Ω) (hij : i ≤ j) (hj : j < s.grid.k) (hf : Confined x R f) :
    Confined x (R+Real.sqrt (s.grid.t (j+1))/5)
      (((h.frozenStage j).V (restore W z)-(h.frozenStage i).V (restore W z)) f) := by
  have hstep : ∀ l, i ≤ l → l ≤ j → Confined x (R+Real.sqrt (s.grid.t (j+1))/5)
      (((h.frozenStage l).V (restore W z)-(h.frozenStage i).V (restore W z)) f) := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self,ContinuousLinearMap.zero_apply]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
      exact fun _ => hy
    | succ l hl ih =>
      intro hu
      rw [h.frozen_step,add_sub_right_comm,ContinuousLinearMap.add_apply]
      exact (ih (Nat.le_of_succ_le hu)).add ((update_support s l _ hf).mono
        (add_le_add_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
          (s.grid.increasing (Nat.succ_le_succ (Nat.le_of_succ_le hu)) hj)) (by norm_num : (0:ℝ) ≤ 5)) R))
  exact hstep j hij le_rfl

namespace Room

theorem frozen_update (h : s.Room w) (j : ℕ) (z : ℕ → Ω)
    (hs : τ ≤ s.grid.t (j+1)/(⌊A⌋₊:ℝ)^2) :
    Warms hτ (priceAt s j) (leak ⌊A⌋₊ * priceAt s j)
      (s.update j (h.frozenMask j z)) := by
  have hk : ‖Screen.multiplication (h.frozenMask j z)‖ ≤ 1 :=
    (Screen.multiplication_mask _ fun x => ψ_range _).norm_le
  have hm : 0 ≤ q.setup.M := q.setup.nonneg
  exact warm_χ (s.grid.pos _) s.rolling_good.2.1.1 hm hs hk

variable (h : s.Room w) (z : ℕ → Ω)

def FrozenVacant (z : ℕ → Ω) (x : UnitTorus) (R τ : ℝ) (i j : ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < τ →
    ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → h.frozenMask l z y = 0

theorem frozen_through {g : UnitTorusL2} {u : UnitTorusDomain} {F E : ℝ}
    (hi : i ≤ j) (hv : h.FrozenVacant z x R τ i j)
    (hu : Screen.Supported u (testing R x)) (hg : ‖g‖ ≤ F) (he : ‖g-(u:UnitTorusL2)‖ ≤ E) :
    Prefilter hτ (Shot.price s i j * F) (Shot.price s i j * (leak ⌊A⌋₊ * F + E))
      (((h.frozenStage j).V (restore W z)-(h.frozenStage i).V (restore W z)) g) := by
  have hn : 0 ≤ F := (norm_nonneg _).trans hg
  have hs : 0 ≤ E := (norm_nonneg _).trans he
  have hl : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  induction hi with
  | refl => exact ⟨0,by simp [Shot.price],by simp [Shot.price]⟩
  | @step l hle ih =>
    have hp : 0 ≤ priceAt s l := div_nonneg q.setup.nonneg (s.grid.pos _).le
    have hh := ih (fun k hk => hv k (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.trans (Nat.lt_succ_self l)⟩))
    have hu' : Prefilter hτ (priceAt s l*F) (priceAt s l*(leak ⌊A⌋₊*F+E))
        (s.update l (h.frozenMask l z) g) := by
      rcases le_or_gt τ (s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2) with ht|ht
      · exact (frozen_update (hτ := hτ) h l z ht g hg).mono le_rfl (by
          rw [mul_add]
          linarith only [mul_nonneg hp hs])
      · have hq := quiet_insert s l (h.frozenMask l z) hu
          (hv l (Finset.mem_Ico.mpr ⟨hle, Nat.lt_succ_self l⟩) ht)
        have hk : ‖s.update l (h.frozenMask l z)‖ ≤ priceAt s l := by
          refine (update_norm s l (h.frozenMask l z) zero_le_one ?_).trans_eq (mul_one _)
          intro y
          have hr : h.frozenMask l z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
          rw [abs_of_nonneg hr.1]
          exact hr.2
        refine ⟨0,by rw [norm_zero]; positivity,?_⟩
        rw [map_zero,sub_zero,← sub_zero (s.update l _ g),← hq,← map_sub]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hk he (norm_nonneg _) hp)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hl hn)) hp)
    rw [h.frozen_step,add_sub_right_comm,ContinuousLinearMap.add_apply,
      Shot.price,Finset.sum_Ico_succ_top hle,add_mul,add_mul]
    exact hh.add hu'

end Room

end Gauge
end Critical.Shield.Method.Vary
