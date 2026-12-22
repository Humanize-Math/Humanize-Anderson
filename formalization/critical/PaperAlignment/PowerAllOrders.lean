import PaperAlignment.PowerMicroscopic
import Critical.FastGauge
import Critical.ScorePlan
import FixedMass.Talenti

/-! All orders on a single conull event, with a scale loss on long prefixes. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem T_Lp_all_scales (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000)
    (c D : ℝ) (hc : 0 < c) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup) (K : ℕ → ℝ),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧ ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body) {J : ℝ},
        Trajectory.Body.Safe β J A x →
        ∃ (h : s.Room (-A,x,0)), ∃ E, MeasurableSet E ∧ (ν₀) E = 0 ∧
          ∀ z ∉ E, ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
            ∀ y : UnitTorus, ∀ f : UnitTorusL2, PhysicalInput c D (Real.exp t) y f →
            ∀ p : ℕ, 2 ≤ p → ∀ T : ℝ, Real.exp t^2 ≤ T*(s.sample x).τ →
              MassPower ((h.contact hj ht).G z f) p ((K p*T)^p * Real.exp t^4) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨C,hC,henv⟩ := input_envelope hc D
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  obtain ⟨o,_⟩ := optics_at (Space Ω) hβ zero_lt_one
  filter_upwards [Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)] with B hg hb
  obtain ⟨q,m,hs,_⟩ := make B hb
  refine ⟨q,m,graphFee o q C,hg q m hs,?_⟩
  filter_upwards [face_large hβ,eventually_ge_atTop ((1024/β)^2)] with A ha hlarge
  intro s x J hx
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  have H (j : ℕ) := h.true_fibres j (show MeasurableSet (∅ : Set (Space Ω)) from MeasurableSet.empty)
  choose E hE he hh using H
  refine ⟨h,⋃ j, E j,MeasurableSet.iUnion hE,measure_iUnion_null_iff.mpr ?_,?_⟩
  · intro j
    apply (measureReal_eq_zero_iff).mp
    exact le_antisymm ((he j).trans (by simp)) measureReal_nonneg
  intro z hz j t hj ht y f hf p hp T hT
  obtain ⟨v,_,hv⟩ := hh j z (fun h => hz (mem_iUnion.mpr ⟨j,h⟩))
  obtain ⟨p,rfl⟩ := (show ∃ r : ℕ, p = r+2 from ⟨p-2,by omega⟩)
  exact arc_graph o h hj ht (s.valid hx) ha ⟨v,hv⟩ hT (henv (Real.exp_pos _) hf).1 p

/-- At every prescribed finite order, recover the manuscript's power of A
for all observation radii in a growing neighborhood of the microscopic scale. -/
theorem T_Lp_near (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000)
    (c D : ℝ) (hc : 0 < c) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ p : ℕ, 2 ≤ p → ∀ χ : ℝ, 0 < χ → ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body) {J : ℝ},
        Trajectory.Body.Safe β J A x →
        ∃ (h : s.Room (-A,x,0)), ∃ E, MeasurableSet E ∧ (ν₀) E = 0 ∧
          ∀ z ∉ E, ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
            Real.exp t^2 ≤ A^(χ/(2*p))*(s.sample x).τ →
            ∀ y : UnitTorus, ∀ f : UnitTorusL2, PhysicalInput c D (Real.exp t) y f →
              MassPower ((h.contact hj ht).G z f) p (A^χ * Real.exp t^4) := by
  filter_upwards [T_Lp_all_scales W φ β hβ hu c D hc] with B he
  obtain ⟨q,m,K,hh,hm⟩ := he
  refine ⟨q,m,hh,?_⟩
  intro p hp χ hχ
  filter_upwards [hm,graph_asymptotic (K p) χ (by omega : 0 < p) hχ] with A ha hb
  intro s x J hx
  obtain ⟨h,E,hE,he,hg⟩ := ha s x hx
  refine ⟨h,E,hE,he,?_⟩
  intro z hz j t hj ht ht' y f hf
  exact (hg z hz hj ht y f hf p hp _ ht').mono (mul_le_mul_of_nonneg_right hb (by positivity))

end Critical.Shield.Method.Vary.Gauge.Room
