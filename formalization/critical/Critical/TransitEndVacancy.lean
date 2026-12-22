import Critical.TransitEndSilent
import Critical.TransitEndFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndVacancyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

namespace Shot

theorem Prefilter.norm_bound {τ C : ℝ} {hτ : 0 < τ}
    {f : UnitTorusL2} (hf : Prefilter hτ C 0 f) : ‖f‖ ≤ C := by
  obtain ⟨g,hg,hg'⟩ := hf
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp hg')]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans hg

end Shot
namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (z : ℕ → Ω)
variable {x : UnitTorus} {R τ ε C : ℝ} {hτ : 0 < τ}
local notation "c₀" => h.faceContact hj
local notation "τ₀" => s.grid.t (j+1)
local notation "γ" => 10*q.setup.δ

def Vacant (z : ℕ → Ω) (x : UnitTorus) (R τ : ℝ) (i j : ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < τ →
    ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → h.mask l z y = 0

theorem prefilter_through {g : UnitTorusL2} {u : UnitTorusDomain} {F E : ℝ}
    (hi : i ≤ j) (hv : h.Vacant z x R τ i j)
    (hu : Screen.Supported u (testing R x)) (hg : ‖g‖ ≤ F) (he : ‖g-(u:UnitTorusL2)‖ ≤ E) :
    Prefilter hτ (Shot.price s i j * F) (Shot.price s i j * (leak ⌊A⌋₊ * F + E))
      ((s.potentialAt j w z-s.potentialAt i w z) g) := by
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
        (s.update l (h.mask l z) g) := by
      rcases le_or_gt τ (s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2) with ht|ht
      · exact (warm_update (hτ := hτ) h l z ht g hg).mono le_rfl (by
          rw [mul_add]
          linarith only [mul_nonneg hp hs])
      · have hq := quiet_insert s l (h.mask l z) hu
          (hv l (Finset.mem_Ico.mpr ⟨hle, Nat.lt_succ_self l⟩) ht)
        have hk : ‖s.update l (h.mask l z)‖ ≤ priceAt s l := by
          refine (update_norm s l (h.mask l z) zero_le_one ?_).trans_eq (mul_one _)
          intro y
          have hr : h.mask l z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
          rw [abs_of_nonneg hr.1]
          exact hr.2
        refine ⟨0,by rw [norm_zero]; positivity,?_⟩
        rw [map_zero,sub_zero,← sub_zero (s.update l _ g),← hq,← map_sub]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hk he (norm_nonneg _) hp)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hl hn)) hp)
    rw [h.evolve,add_sub_right_comm,ContinuousLinearMap.add_apply,
      Shot.price,Finset.sum_Ico_succ_top hle,add_mul,add_mul]
    exact hh.add hu'

theorem prefilter_solution (hi : i ≤ j) (hv : h.Vacant z x R τ i j) (he : 0 ≤ ε)
    {f : UnitTorusL2} (hf : Prefilter hτ C 0 f)
    (hr : Local.Ritz h.symbol (h.layer j z) τ₀ ε (testing R x) Set.univ f) :
    let F := columnSize (c₀) C
    Prefilter hτ (Shot.price s i j * F) (Shot.price s i j * (leak ⌊A⌋₊ * F + τ₀ * Real.sqrt (ε/γ)))
      ((s.potentialAt j w z-s.potentialAt i w z) ((c₀).G z f)) := by
  have hd : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.layer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.layer j z v⟫_ℂ :=
    (h.stage j).symmetric (restore W z)
  obtain ⟨u,hu,hu'⟩ := hr.approx (s.grid.pos _) hd he (h.gap hj z) hs (h.face_solve hj z f)
  have hg : ‖(c₀).G z f‖ ≤ columnSize (c₀) C :=
    (((c₀).G z).le_opNorm _).trans (mul_le_mul (show ‖(c₀).G z‖ ≤ (c₀).S/β from
      ((c₀).solve z).choose_spec.2) hf.norm_bound (norm_nonneg _)
        (div_nonneg (c₀).positive.le (c₀).pos.le))
  exact h.prefilter_through z hi hv hu hg hu'

end Room

end Gauge
end Critical.Shield.Method.Vary
