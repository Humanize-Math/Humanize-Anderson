import Critical.ModulationTape
import Critical.ModulationCollect

/-! All trial estimates follow from the prefix alarms on the
physical mesh, including the two signed character shifts. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance modChecksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modChecksTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open Charge
theorem physical_checks (B L : ℝ) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) {x : ℝ},
      |x| ≤ 2*β/1000 → (∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j) →
      let y := m.physicalContact W φ q p r h u ht hp hd
      let A := amplitudeSq p.i y.S p.g
      p.i.ε^2 ≤ y.S → y.S^2/p.i.ε^4 ≤ N^(1/8:ℝ) →
      A ≤ 1 ∧ ∀ k, squareSum (periodicFrequency 1 k) ≤ 128 →
        Checks k φ (Seed.copy W 0) p.i y (Real.sqrt y.S) (waveFactor φ*Real.sqrt A)
          (A^2/y.S) (doubleFactor φ*A/y.S) p.g p.c := by
  let C := 1+8*waveFactor φ
  let H₀ := historyFactor q (L+1) B
  have htend := (tendsto_id.const_mul_atTop q.setup.beta).atTop_div_const
    (by norm_num : (0:ℝ) < 20)
  filter_upwards [eventually_ge_atTop (2*(φ.radius+3)),
    htend.eventually (eventually_ge_atTop (1+Real.log (8*(L+1+B+1))/2)),
    clip_rate (C^2) (clippingCost φ B),
    history_rate ((C*8000000)^2) H₀ q.setup.loss.K q.setup.beta (sq_nonneg _)]
      with N hn hs hc' hh'
  intro p r h ht hp hd u x hx hr y A hu hx'
  let V := Seed.copy W 0
  have hi := point_clear φ hn p
  have hi' : p.i.ε * φ.radius < 1 / 2 := by linarith only [hi,p.i.positive]
  have hl : 1 ≤ y.S^2/p.i.ε^4 := by
    have hh := (one_le_div (sq_pos_of_pos p.i.positive)).mpr hu
    exact (one_le_pow₀ (n := 2) hh).trans_eq (by ring)
  obtain ⟨hg,hq⟩ := point_rates p
  have he : A = p.g^2*(y.S^2/p.i.ε^4) := by unfold A amplitudeSq; ring
  obtain ⟨ha',hclip⟩ := hc' (sq_pos_of_pos p.g_positive) hq hl hx'
  have han : A ≤ 1 := he.trans_le ha'
  have hhist := hh' hg hl (Nat.cast_nonneg u.k) ((Nat.cast_le.mpr u.stop).trans r.count)
    (show 0 ≤ layerCost (B := B) q p y.S by unfold layerCost; positivity)
    (layer_price h.hl h.hb y.positive)
  rw [← he] at hclip hhist
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hi
  have hdc : Density.Small (Seed.product P) (Density.clipWeight φ V p.i B y.S)
      (clippingCost φ B*A^6) := Density.clip_small φ V p.i h.hb hu hD
  have hsp : Sparse (Seed.product P) (Density.clipOperator φ V p.i B y.S)
      (Real.sqrt (clippingCost φ B*A^6)) :=
    ⟨Real.sqrt_nonneg _,_,_,hdc,Density.clip_bounds φ V p.i B y.S,(Real.sq_sqrt hdc.positive).symm.le⟩
  refine ⟨han,fun k hk => ?_⟩
  have hl' (j) (hj : j < u.k) := m.layer_shifts W φ q p r h ht hp u hj (-k)
    (negative_small k hk) (fun l => (hr j hj l).trans (deviation_small r j
      (hj.trans_le u.stop) h.hl h.hb (by rw [p.size.length]; linarith only [p.i.length_pos,p.size.length])
      hs hx))
  refine collected k φ V p.i y (matrixCube_of_upper p.symm p.cube) rfl hi' hk rfl
    (hsp.commuting (Real.sqrt_nonneg _) ?_) hl' (m.mod_split W φ q p r h ht hp hd u) ?_
  · intro z
    rw [Density.clipOperator,bracket_scale,shift_commutes,smul_zero]
  · exact trial_price (by unfold waveFactor; positivity) hdc.positive
      (by unfold layerCost; positivity) (Nat.cast_nonneg _) han hclip hhist

end Critical.Shield.Method
