import Critical.ScoreShift
import Critical.ScoreIntervals
import Critical.AlarmRawMoving

/-! The two delayed increments cost little on the intermediate cut.
Only ordinary (non-marked) estimates and small fixed-cut means enter
the resulting upper bound. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan

def Faint (v : ℕ → Visit (law P : Measure (Space Ω)) scope) : Prop :=
  ∀ {α : ℝ} (ha : 0 < α), 1/8 ≤ α → ∀ {i j : ℕ}, i ≤ j → ∀ k : RareWeakPDETest,
    Tendsto (fun n => |∫ z, value ha (v n) i j k z ∂supply P|) atTop (𝓝 0)

theorem Faint.sub (h : Faint v) {ρ : ℕ → ℕ} (ht : StrictMono ρ) : Faint (v ∘ ρ) :=
  by intro α ha hα i j hij k; exact (h ha hα hij k).comp ht.tendsto_atTop

variable {z : ℕ → Space Ω}

def Light (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (ha : 0 < α)
    (k : RareWeakPDETest) (z : ℕ → Space Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in rareIteratedLimit,
    ((v p.2).stamp (p.1+1)/(v p.2).time) *
      ⟪(v p.2).observedAt (p.1+1) ha (z p.2) k.asLp,k.asLp⟫_ℝ ≤ ε

theorem light (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (h : Faint v) (t : Timing v) (ha : 0 < α) (hα : 1/8 ≤ α) (k : RareWeakPDETest)
    {D : ℝ} (h₀ : ∀ i j, i ≤ j → ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ‖Scan.offset ha (a n) i j k.asLp k.asLp (z n)‖ ≤ Mark.cost D ((v n).relative j) k + E n) :
    Light v ha k z := by
  let X (i j n : ℕ) := Scan.offset ha (a n) i j k.asLp k.asLp (z n)
  let Y (i j n : ℕ) := |∫ u, value ha (v n) i j k u ∂supply P|
  let u (j : ℕ) := j/2+1
  have hu (j : ℕ) : u j ≤ j+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have hc := Mark.cost_limit t D k
  have hh : Tendsto (fun p : ℕ × ℕ => |X (u p.1) (p.1+1) p.2|) rareIteratedLimit (𝓝 0) := by
    refine quiet hc (fun j => ?_)
    simpa only [X,Real.norm_eq_abs] using h₀ _ _ (hu j)
  have hg : Tendsto (fun p : ℕ × ℕ => |X (u p.1) (u p.1) p.2|) rareIteratedLimit (𝓝 0) := by
    refine quiet (hc.comp midway) (fun j => ?_)
    simpa only [X,Function.comp_apply,Real.norm_eq_abs,u] using h₀ _ _ (le_refl (u j))
  have hy : Tendsto (fun p : ℕ × ℕ => Y (u p.1) (p.1+1) p.2) rareIteratedLimit (𝓝 0) :=
    tendsto_rareIteratedLimit_of_fixed_limits (fun j => h ha hα (hu j) k) tendsto_const_nhds
  have hy' : Tendsto (fun p : ℕ × ℕ => Y (u p.1) (u p.1) p.2) rareIteratedLimit (𝓝 0) :=
    tendsto_rareIteratedLimit_of_fixed_limits (fun j => h ha hα (le_refl (u j)) k) tendsto_const_nhds
  have hx := (middle_time t).const_mul (2 * fee q α * ‖k.asLp‖ * α * TestingScale.energy k)
  have hr := (delay_ratio t).mul_const (fee q α * ‖k.asLp‖ * ‖k.asLp‖)
  have hf := (hx.add (((hh.add hg).add hy).add hy')).add hr
  simp only [add_zero,mul_zero,zero_mul] at hf
  let w := Alarm.windows v z
  have hp : Tendsto (fun n => (w n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hlen (fun n => (hor n).high)
  let r := Direct.cleanScale hp
  intro ε hε
  filter_upwards [hf.eventually (gt_mem_nhds hε),
    iterated_second.eventually (r.vanishing.eventually (gt_mem_nhds zero_lt_one)),
    iterated_second.eventually (r.ready k)] with p hh ht hr
  obtain ⟨f,hf,_,_,he⟩ := hr
  exact (shift (hor p.2) ht.le ha (a p.2) (hu p.1) k (z p.2) f hf he).trans hh.le

end Critical.Shield.Alarm.Selection

