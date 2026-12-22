import Critical.ContactSeedCumulant
import Critical.ContactSeedQuadratic
import Critical.ContactSeedPrice

/-! Compare the actual screened field with the linear Gaussian
field, removing the constant drift separately in each slot. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

def startEntry {t : ℝ} (ht : 0 < t) (v : Visit (law P : Measure (Space Ω)) scope)
    (u : UnitTorus × UnitTorus) (z : Space Ω) :=
  physicalHeatSmoothedKernel ht ((full v).field 0 (start v) z) u

def drift (c t : ℝ) (u : UnitTorus × UnitTorus) : ℂ :=
  -((c-1:ℝ):ℂ)*(compactTorusHeat4 1 (t+t) (u.1-u.2) : ℂ)

theorem start_meas (h : v.p.Origin W φ L B) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) : Measurable (startEntry ht v u) :=
  measurable_kernelPair ((full v).measurable_field h.regular (Nat.zero_le _) (start_region v))
    (physicalHeatVector ht u.1) (physicalHeatVector ht u.2)

theorem start_mem (h : v.p.Origin W φ L B) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) : MemLp (startEntry ht v u) n (supply P) := by
  obtain ⟨C,hC,hb⟩ := (full v).bounded h (Nat.zero_le _)
  let f := physicalHeatVector ht u.1
  let g := physicalHeatVector ht u.2
  refine MemLp.of_bound (start_meas h ht u).aestronglyMeasurable (‖f‖*(C*‖g‖)) ?_
  filter_upwards with z
  exact (norm_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left
    ((((full v).field 0 (start v) z).le_opNorm g).trans (mul_le_mul_of_nonneg_right
      (hb _ (start_region v) z).1 (norm_nonneg _))) (norm_nonneg _))

theorem slot_split (h : v.p.Born W φ L B c) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) (z : Space Ω) :
    let F := Resampling.field φ (Seed.copy W 0) v.p.i z
    startEntry ht v u z-drift c t u-rawEntry v.p.i ht u F =
      physicalHeatSmoothedKernel ht (first v z) u + clipEntry v.p.i ht u B F := by
  rintro F
  rcases u with ⟨x,y⟩
  let V := (full v).field 0 (start v) z
  have he := physicalInitialKernel_sub_raw_eq_quadratic_add_clipping_sub_counterterm ht B
    v.p.i.strength v.p.i.ε (c-1) F V x y
  have hf : first v z = V - initialEffectivePotential B v.p.i.strength v.p.i.ε (c-1) F := by
    rw [first,(multiplier h z).2]
    exact (sub_eq_add_neg V _).symm
  rw [hf,physicalHeatSmoothedKernel_sub_operator]
  dsimp only [startEntry,drift,rawEntry,clipEntry]
  unfold V at he ⊢
  linear_combination he

theorem slot_error (h : v.p.Born W φ L B c) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) {Q T : ℝ} (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hn : 0 < n)
    (hq : eLpNorm (fun z => physicalHeatSmoothedKernel ht (first v z) u) n (supply P)
      ≤ ENNReal.ofReal Q)
    (hd : eLpNorm (clipEntry v.p.i ht u B ∘ Resampling.field φ (Seed.copy W 0) v.p.i)
      n (supply P) ≤ ENNReal.ofReal T) :
    eLpNorm (fun z => startEntry ht v u z-drift c t u-
      rawEntry v.p.i ht u (Resampling.field φ (Seed.copy W 0) v.p.i z)) n (supply P) ≤
        ENNReal.ofReal (Q+T) := by
  have hm := (clip_meas v.p.i ht u B).comp
    (Resampling.field_measurable φ (Seed.copy W 0) v.p.i)
  simp_rw [slot_split h ht]
  rw [ENNReal.ofReal_add hQ hT]
  exact (eLpNorm_add_le (first_meas h.origin ht u).aestronglyMeasurable hm.aestronglyMeasurable
    (by exact_mod_cast (show 1 ≤ n from hn) : (1:ℝ≥0∞) ≤ n)).trans (add_le_add hq hd)

end Critical.Shield.Alarm.OffBall.Source.Boot
