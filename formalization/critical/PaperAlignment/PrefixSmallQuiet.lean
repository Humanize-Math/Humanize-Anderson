import PaperAlignment.PrefixSmallCrop
import PaperAlignment.PowerMicroHalf

/-! The transfer only involves the masks before the selected contact. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixGreenMicroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Metric
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable (h : s.Room w)

open Alarm.OffBall

/-- Only cells comparable with the terminal time are charged. Uniformity
in the disclosed ball permits a separate choice for each summand. -/
theorem prefix_quiet {κ H ρ Y : ℝ} (hj : j ≤ s.grid.k)
    (hc : h.CellsTo Y κ H) (hy : s.grid.logPoint j ≤ Y) (d : ℕ) (x y : UnitTorus) {D₀ : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (closedBall y ρ)).space] D₀)
    (hr : ∀ l < j, s.grid.t j ≤ A^d*s.grid.t (l+1) →
      ρ ≤ κ*Real.sqrt (s.grid.t (l+1))) :
    (ν₀).real ({z | ¬ h.Quiet j d x z} ∩ D₀) ≤
      j*((2*(A^(d+2)+2)+1)^4*(Real.exp (-κ*A)*(ν₀).real D₀ + Real.exp (-H*A))) := by
  let τ := Real.exp (-κ*A)*(ν₀).real D₀ + Real.exp (-H*A)
  have hp : 0 ≤ τ := add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (Real.exp_pos _).le
  let M := A^(d+2)+2
  have ha₀ := s.pos
  have hM : 0 < M := by unfold M; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun i : Fin (p l).n => x ∈ ball ((p l).center i) (M*r l))
  let U (l : ℕ) := if s.grid.t j ≤ A^d*s.grid.t (l+1) then
    ⋃ i ∈ I₀ l, (h.alarmCell l i ∩ D₀) else ∅
  refine le_trans (b := (ν₀).real (⋃ l ∈ Finset.range j, U l)) (measureReal_mono ?_) ?_
  · rintro z ⟨hz,hD⟩
    by_contra hn
    apply hz
    intro l hl ht u hu
    by_contra ht'
    apply hn
    apply Set.mem_biUnion (Finset.mem_range.mpr hl)
    unfold U
    rw [if_pos ht]
    refine (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ⟨?_,hD⟩)
    · have h₀ : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₁ : 1 ≤ A := by linarith only [s.large]
      have h₂ : Real.sqrt (s.grid.t j) ≤ A^d*r l := by
        unfold r
        rw [← Real.sqrt_sq (pow_nonneg ha₀.le d),← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (ht.trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ (one_le_pow₀ h₁) (by decide)) (s.grid.pos _).le))
      have h₃ : A^2*Real.sqrt (s.grid.t j) ≤ A^(d+2)*r l := by
        rw [pow_add,mul_comm (A^d),mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
      rw [mem_ball,dist_comm]
      rw [dist_comm u] at hn
      change dist u x ≤ A^2*Real.sqrt (s.grid.t j)+r l/10 at hu
      exact (dist_triangle _ u _).trans_lt (by unfold M; linarith only [hu,h₀,h₃,hn])
    · have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 l ((p l).label u)
      apply he.subset
      rw [Method.active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact ht'
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  change _ ≤ (j:ℝ)*((2*M+1)^4*τ)
  rw [show (j:ℝ)*((2*M+1)^4*τ) = ∑ _ ∈ Finset.range j, (2*M+1)^4*τ by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
  refine Finset.sum_le_sum fun l hl => ?_
  unfold U
  split
  next htc =>
    have ht := (Finset.mem_range.mp hl).trans_le hj
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (h.alarmCell l i ∩ D₀) ≤ τ from ?_)).trans ?_)
    · have hρ := hr l (Finset.mem_range.mp hl) htc
      rw [h.alarmCell_eq]
      exact hc l ((Finset.mem_range.mp hl).trans_le hj)
        ((s.grid.logPoint_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hl))).trans hy) i y D₀
        (rawInfo_mono (closedBall_subset_closedBall hρ) D₀ he)
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  rw [measureReal_empty]
  exact mul_nonneg (by positivity) hp

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixGreenLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source
variable {W φ} {β B A N Q J R : ℝ} {q : Plan β} {m : Method q.setup}

theorem prefix_microRatio {χ : ℝ} (N Q:ℝ) (hχ:0 < χ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : Trajectory.Body} (h : s.Room (-A,x,0))
      {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ 0 → (Real.exp t)^2 ≤ A^28*s.startTime →
      h.CellsTo t χ (max 0 Q + 3) →
      (∃ E : Set (ℕ → Ω), MeasurableSet E ∧
        (ν₀).real E ≤ Real.exp (-8*((max 0 Q + 3)*A)) ∧
        ∀ z ∉ E, PowerArc16 (h.contact hj.le ht) z (A^(1:ℝ)) (ratioConst+1)) →
      (∀ p : UnitTorus × UnitTorus,
        (ν₀).real {z | A^(-1/8:ℝ)/2 < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z}
          ≤ Real.exp (-greenRate ⌈N⌉₊ A*A)/8) →
      ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
        U ⊆ Metric.closedBall y (Real.exp t/A^20) →
        Cloud.SmallConclusion ν₀ (rawInfo W U).space
          {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z} A N Q := by
  let d : Spatial.Deep.Depth := ⟨max 0 Q+3,by linarith only [le_max_left 0 Q]⟩
  filter_upwards [Cloud.polynomial_product N Q,micro_transfer W φ m B d,
    green_refresh_price q hχ ⌈N⌉₊ 28,eventually_ge_atTop (1/χ), eventually_ge_atTop (16:ℝ)]
    with A hp hc hq hn ha
  intro s x h j t hj ht hu hτ hcell hcol ht₁ p y U hU
  have ha₁ : 1 ≤ A := by linarith only [ha]
  let a := h.contact hj.le ht
  let ρ := Real.exp t/A^20
  let V := Metric.closedBall y ρ
  have hρ : 0 < ρ := by have := s.pos; unfold ρ; positivity
  obtain ⟨exc,_,hexc,htest⟩ := hc h hj ht hu hτ hcol y hρ le_rfl
  let E := {z | A^(-1/8:ℝ) < entrySizeRatio a p (Real.exp t) z}
  let T := {z | A^(-1/8:ℝ)/2 < entrySizeRatio a p (Real.exp t) z}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (entry_measRatio _ _ _)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (entry_measRatio _ _ _)
  have hex : (insideRefresh W y ρ).real exc ≤ Real.exp (-(max 0 Q+2)*A)/8 := by
    refine hexc.trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    refine (mul_le_mul_of_nonneg_left (show 8 ≤ Real.exp 7 by
      linarith only [Real.add_one_le_exp 7]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change -(max 0 Q + 3)*A + 7 ≤ -(max 0 Q + 2)*A
    linarith only [ha]
  refine hp (rawInfo W U).le hE ?_
  intro S hS
  have hS' : MeasurableSet[(rawInfo W V).space] S := rawInfo_mono hU S hS
  have hi : Indep (rawInfo W V).space (rawInfo W Vᶜ).space (ν₀) :=
    rawRead_indep W disjoint_compl_right
  have hquiet : ∀ L, MeasurableSet[(rawInfo W V).space] L →
      (ν₀).real ({z | ¬ h.Quiet j 28 y z} ∩ L) ≤
        Real.exp (-greenRate ⌈N⌉₊ A*A)/16 * (ν₀).real L + Real.exp (-(max 0 Q + 2)*A)/16 := by
    intro L hL'
    exact (h.prefix_quiet hj.le hcell ht.1 28 y y hL'
      (fun l hlj _ => micro_quiet_radius hχ hn hτ le_rfl (hlj.trans hj))).trans
      (hq ((Nat.cast_le.mpr hj.le).trans s.grid.count) (by linarith) measureReal_nonneg)
  have hs : (ν₀).real (E ∩ S) ≤ Real.exp (-greenRate ⌈N⌉₊ A*A)/4 * (ν₀).real S +
      Real.exp (-(max 0 Q + 2)*A)/4 := by
    refine Twin.refreshed_small (rawInfo W Vᶜ).le (rawInfo W V).le hi hS' hT hE (F:=exc)
      (Real.exp_pos _).le (ht₁ p) hex hquiet ?_
    filter_upwards [htest] with z hz hf h₁ h₂ h₃
    have hu := hz hf (not_not.mp h₁) (not_not.mp h₂) p
    change A^(-1/8:ℝ) < entrySizeRatio a p (Real.exp t) z.1 at h₃
    change A^(-1/8:ℝ)/2 < entrySizeRatio a p (Real.exp t) z.2
    linarith only [hu,h₃]
  exact hs.trans (add_le_add le_rfl (by linarith only [Real.exp_pos (-(max 0 Q + 2)*A)]))

end Critical.Shield.Method.Vary.Gauge.Room
end
