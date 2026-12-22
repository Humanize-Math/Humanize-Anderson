import Critical.ResidualInsert
import Critical.ResidualPrice
import Critical.ResidualClip

/-! The exact, possibly correlated, physical history satisfies
the fourth moment tests for every deterministic L² input. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance rsActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsActualTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Charge Outer.Residual

def rawScale (φ : UnitTorusMollifier) := 8*φ.exists_initialNoiseTest_scale.choose^2

theorem physical_controlled (B L J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) {x : ℝ},
      |x| ≤ 2*β/1000 → (∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j) →
      |p.c-1| ≤ J*p.g^2/p.i.ε^2 →
      let y := m.physicalContact W φ q p r h u ht hp hd
      p.i.ε^2 ≤ y.S → y.S^2/p.i.ε^4 ≤ N^(1/8:ℝ) →
      Controlled φ (Seed.copy W 0) p.i y p.g p.c (amplitudeSq p.i y.S p.g)
        (rawScale φ) J := by
  let C := 2+32*rawScale φ
  let D := φ.exists_initialNoiseTest_scale.choose
  let H₀ := historyFactor q (L+1) B
  have hc : 0 ≤ C := by unfold C rawScale; positivity
  have htend := (tendsto_id.const_mul_atTop (show 0 < β from q.setup.beta)).atTop_div_const
    (by norm_num : (0:ℝ) < 20)
  filter_upwards [eventually_ge_atTop (2*(φ.radius+3)),
    htend.eventually (eventually_ge_atTop (1+Real.log (8*(L+1+B+1))/2)),
    clip_rate C (clipFee B D),history_rate C H₀ q.setup.loss.K (half_pos q.setup.beta) hc]
    with N hn hs hc' hh'
  intro p r h ht hp hd u x hx hr hm y hu hx'
  have hi := point_clear φ hn p
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hi
  obtain ⟨hl,ha⟩ := point_scale p hu hj hm
  obtain ⟨hg,hq⟩ := point_rates p
  have he : amplitudeSq p.i y.S p.g = p.g^2*(y.S^2/p.i.ε^4) := by unfold amplitudeSq; ring
  obtain ⟨ha',hclip⟩ := hc' (sq_pos_of_pos p.g_positive) hq hl hx'
  have hhist := hh' hg hl (Nat.cast_nonneg u.k) ((Nat.cast_le.mpr u.stop).trans r.count)
    (show 0 ≤ fourthCost (B := B) q p y.S by unfold fourthCost; positivity)
    (fourth_price h.hl h.hb y.positive)
  let V := Seed.copy W 0
  obtain ⟨htf,hnf⟩ := Residual.contract y (matrixCube_of_upper p.symm p.cube) rfl
  have hf : Free φ V p.i y p.g (amplitudeSq p.i y.S p.g) (rawScale φ) :=
    ⟨by unfold amplitudeSq;positivity,he.trans_le ha',by unfold rawScale;positivity,⟨_,htf⟩,hnf,
      source_covered φ V p.i y.S p.g hD⟩
  refine ⟨hf,hj,ha,history φ V p.i y hf (clip_covered φ V p.i h.hb hu hD)
    (S := m.layerAt W φ q p r h y.S) (n := u.k) (C := fourthCost (B := B) q p y.S) ?_
    (m.mod_split W φ q p r h ht hp hd u) ?_ ?_⟩
  · intro j hj
    refine m.layer_covered W φ q p r h ht hp u hj (fun k => (hr j hj k).trans ?_)
    exact deviation_small r j (hj.trans_le u.stop) h.hl h.hb
      (by rw [p.size.length]; linarith only [p.i.length_pos,p.size.length]) hs hx
  · change 2*(C*(clipFee B D*(amplitudeSq p.i y.S p.g)^6)) ≤ _
    rw [he]
    exact hclip
  · rw [he]
    exact hhist

end Critical.Shield.Method
