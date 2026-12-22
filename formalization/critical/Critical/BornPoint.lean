import Critical.BornScale

/-! The scalar initial error on the actual frozen operator. Inputs
only concern its position, the physical mass window and the prefix
alarm probabilities. The clipping and history errors are paid here. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance bornPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance bornPointTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Charge
open Trajectory (probeValue)

theorem physical_scalar (B L J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) {x K M δ : ℝ},
      |x| ≤ 2*β/1000 → (∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j) →
      |p.c-1| ≤ J*p.g^2/p.i.ε^2 → 1 ≤ M → M ≤ N → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
      let y := m.physicalContact W φ q p r h u ht hp hd
      p.i.ε^2 ≤ y.S → y.S^2/p.i.ε^4 ≤ N^(1/8:ℝ) →
      |y.S*(∫ z, probeValue (remainder φ (Seed.copy W 0) p.i y p.g p.c) 0 z ∂π₀).re| <
        p.g^2*(K*M^(-δ))/6144 := by
  let C := 2+6*energyPrice φ
  let H := historyFactor q (L+1) B
  have hc : 0 ≤ C := by unfold C energyPrice; positivity
  have htend := (tendsto_id.const_mul_atTop (show 0 < β from q.setup.beta)).atTop_div_const
    (by norm_num : (0:ℝ) < 20)
  filter_upwards [eventually_ge_atTop (2*(φ.radius+3)),
    htend.eventually (eventually_ge_atTop (1+Real.log (8*(L+1+B+1))/2)),
    clip_rate C (clippingCost φ B),history_rate C H q.setup.loss.K q.setup.beta hc,
    mean_rate (scalarPrice φ J β)] with N hn hs hc' hh' hv
  intro p r h ht hp hd u x K M δ hx hr hm hM hM' hk hd₁ hd₂ y hu hx'
  have hi := point_clear φ hn p
  have hi' : p.i.ε * φ.radius < 1 / 2 := by linarith only [hi,p.i.positive]
  obtain ⟨hl,ha⟩ := point_scale p hu hj hm
  obtain ⟨hg,hq⟩ := point_rates p
  have hq' := sq_pos_of_pos p.g_positive
  have he : amplitudeSq p.i y.S p.g = p.g^2*(y.S^2/p.i.ε^4) := by unfold amplitudeSq; ring
  obtain ⟨ha',hclip⟩ := hc' hq' hq hl hx'
  have hp' : 0 < amplitudeSq p.i y.S p.g := he.symm ▸ mul_pos hq' (zero_lt_one.trans_le hl)
  have han : amplitudeSq p.i y.S p.g ≤ 1 := he.trans_le ha'
  have hcost := m.inserted_error W φ q p r h ht hp hd u hx
    hs hr hi hu han
  have hhist := hh' hg hl (Nat.cast_nonneg u.k) ((Nat.cast_le.mpr u.stop).trans r.count)
    (show 0 ≤ layerCost (B := B) q p y.S by unfold layerCost; positivity)
    (layer_price h.hl h.hb y.positive)
  have hz : Stay.Second π₀ (insertionWave φ (Seed.copy W 0) p.i y p.g p.c)
      ((amplitudeSq p.i y.S p.g)^4) := by
    refine ⟨hcost.integrable,hcost.bound.trans ?_⟩
    rw [he]
    exact (add_le_add hclip hhist).trans_eq (add_halves _)
  have h₀ : 0 ≤ q.setup.potential/micro (L+1) B p.i :=
    div_nonneg q.setup.bound (micro_pos h.hl h.hb _).le
  refine (scalar_error φ (Seed.copy W 0) p.i y (matrixCube_of_upper p.symm p.cube)
    rfl h₀ (m.reached_uniform W φ q p r h ht hp u.stop) hi' hj hp' han rfl ha hz).trans_lt ?_
  rw [he]
  exact hv hq' hq hl hx' hM hM' hk hd₁ hd₂

end Critical.Shield.Method
