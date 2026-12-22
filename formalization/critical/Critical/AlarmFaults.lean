import Critical.AlarmCampaign
import FixedMass.RareIndependentCellCount

/-! Exclusions along a selected sequence.  Earlier relaxed triggers
already have the uniform positive rate from the prefix hypothesis,
and the microscopic clipping cost is larger than the selection rate. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Readout Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {β M : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
  {b : ℕ → Visit μ scope}

namespace Faults

def empty (b : ℕ → Visit μ scope) (M : ℝ) : Faults b M where
  bad _ _ := ∅
  negligible _ := ⟨M+rate M+|M|+1,by linarith only [neg_le_abs M],
    .of_forall fun _ => by rw [measure_empty]; exact bot_le⟩

def adjoin (d : Faults b M) (S : ℕ → Set Z)
    {c : ℝ} (hc : rate M < c) (h : ∀ᶠ n in atTop,
      μ (S n) ≤ ENNReal.ofReal (Real.exp (-c*length b n))) : Faults b M where
  bad
    | 0 => S
    | k+1 => d.bad k
  negligible
    | 0 => ⟨c,hc,h⟩
    | k+1 => d.negligible k

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem ceiling (hr : ∀ n, Regular (b n).p) (hm : Tendsto (margin b) atTop (𝓝 M)) :
    rate M < 3 := by
  have hh : M ≤ 1+2*β/1000 :=
    le_of_tendsto hm (.of_forall fun n => ((hr n).margin _ (b n).inside).2)
  unfold rate
  linarith only [hh,s.short]

def clip (d : Faults b M) (hr : ∀ n, Regular (b n).p) (hm : Tendsto (margin b) atTop (𝓝 M))
    (L B : ℕ → ℝ) (h : ∀ n, Start φ (Seed.copy W 0) s (L n) (B n) (b n).p.N (b n).p.i) :
    Faults b M := d.adjoin (fun n => changed φ (Seed.copy W 0) (B n) (b n).p.i)
      (ceiling hr hm) (.of_forall fun n => by
        rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω)))
          (s := changed φ (Seed.copy W 0) (B n) (b n).p.i)
          (measure_ne_top _ _)]
        have he : length b n ≤ 2*(b n).p.N := (h n).high
        have hp : 0 < length b n := (b n).p.i.length_pos
        exact ENNReal.ofReal_le_ofReal ((h n).price.trans (Real.exp_le_exp.mpr
          (by linarith only [he,hp]))))

end Faults

theorem Visit.prior_cost [IsFiniteMeasure μ] (a : Visit μ scope) (ha : Regular a.p)
    (j : ℕ) (hj : j < a.j) (u : Fin (a.p.r.tiles j).n) :
    μ (a.p.site j u).event ≤ ENNReal.ofReal (Real.exp (-(β/2)*a.p.i.length)) := by
  rw [← ofReal_measureReal (μ := μ) (s := (a.p.site j u).event) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (a.past j hj u).trans ?_
  change Seed.deviation (a.p.site j u).i (a.p.site j u).x (a.p.site j u).τ
    ((a.p.site j u).r.t ((a.p.site j u).j + 1)) ≤ _
  rw [← (a.p.site j u).price]
  have hl : β/3 ≤ (a.p.site j u).margin := (ha.margin _ (hj.trans a.inside)).1
  have ht : -(rate (a.p.site j u).margin) ≤ -(β/2) := by
    unfold rate
    linarith only [hl,s.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht a.p.i.length_pos.le)

end Critical.Shield.Alarm

