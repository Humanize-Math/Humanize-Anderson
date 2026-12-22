import PaperAlignment.ShapeScoreEscape
import PaperAlignment.ShapeScoreInterleave
import PaperAlignment.ShapeScoreControl
import Critical.ScoreSelection

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segPick : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}



open PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {χ : ℕ → UnitTorusMollifier} {ψ : UnitTorusMollifier} {κ : ℝ}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)}

def UnmarkedStart (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (b : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)) :=
  ∃ c : ℝ, b.p.Born W φ (L+1) B c ∧ b.p.i.strength ≤ 2*Real.pi ∧
    |c-1| * b.p.i.ε^2 * Real.sqrt b.p.i.length ≤ 1

theorem vary_initial_small (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W (χ n) q m L B J (v n).p) :
    ∀ᶠ n in atTop, UnmarkedStart W (χ n) L B (v n) := by
  have ht : Tendsto (fun n => Real.sqrt (length v n)) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hl.eventually_ge_atTop (k^2)] with n hn
    exact Real.le_sqrt_of_sq_le hn
  filter_upwards [ht.eventually_ge_atTop (|J| *(2*Real.pi)^2)] with n hn
  obtain ⟨c,hc,h⟩ := (e n).born
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := (e n).corridor.strength
  refine ⟨c,hc,hs,?_⟩
  have ht' := Real.sqrt_pos.mpr i.length_pos
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne',← mul_div_assoc,div_le_one ht']
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.coupling_pos.le hs 2)
    (abs_nonneg _)).trans hn

def UnmarkedTiny (b : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)) : Prop :=
  ∀ j, b.stamp j * (∫ z, ‖tensor (I := Fin 1) (supply P) (b.effAt j) (Scan.top b j) z‖) ≤
    tiny b.p.i.length^496 / 2

theorem vary_first_small (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hχ : OnSegment χ φ ψ)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    ∀ᶠ n in atTop, UnmarkedTiny (v n) := by
  filter_upwards [h.survey hχ hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hq
  intro j
  have hj : (v n).j-j ≤ (v n).j := Nat.sub_le _ _
  have hx := scan_arc hj (x := Scan.top (v n) j)
    (right_mem_Icc.mpr ((full (v n)).ordered _ hj))
  have hs := (hn _ hj _ hx).1.first
  rw [stamp_field (ha n).1.origin j,top_time] at hs
  have hh := hs.trans (hq (ha n).1.corridor).1
  rw [show (7:ℕ) = 4*1+3 from rfl,quota_eq (v n).p.i.length_pos] at hh
  exact hh

def varyingRow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (b : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True))
    (ho : b.p.Origin W φ L B) : Row W φ q L B := ⟨m,_,b,ho⟩

structure VaryChosen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B K T : ℝ)
    (e : TailRange) (i : ℕ) (F : ℝ → Probes)
    (b : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)) : Prop where
  origin : b.p.Origin W φ (L+1) B
  size : (i:ℝ) ≤ b.p.i.length
  mode : Mark.zeroMode b 0 ≤ K
  indices : ∀ z, (b.site.window z).probes = F (Real.sqrt b.time)
  frequent : Real.exp (-(T*b.p.i.length)) < (supply P).real ((varyingRow W φ m (L+1) B b origin).failures (Shield.Frozen.margin m.H))
  start : UnmarkedStart W φ L B b
  first : UnmarkedTiny b
  geometry : (varyingRow W φ m (L+1) B b origin).Geometry m.width.B
  estimates : ∀ j ≤ b.j, ∀ x ∈ Icc ((full b).logRadius j) ((full b).logRadius (j+1)),
    SmallPoints (supply P) ((full b).field j x) (Force.eighth x)
      (Real.exp x) b.p.i.length (roughThreshold e.f b.p.i.length 4) (min e.z 1) (i+1) e.c

private theorem seg_sub_mark (X : ℕ → ℕ → ℝ) {u : ℝ} {ρ : ℕ → ℕ}
    (ht : Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit)
    (h : Tendsto (fun p : ℕ × ℕ => X p.1 p.2) rareIteratedLimit (𝓝 u)) :
    Tendsto (fun p : ℕ × ℕ => X p.1 (ρ p.2)) rareIteratedLimit (𝓝 u) := h.comp ht

private theorem seg_sub_light (X : ℕ → ℕ → ℝ) {u : ℝ} {ρ : ℕ → ℕ}
    (ht : Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit)
    (h : ∀ᶠ p in rareIteratedLimit, X p.1 p.2 ≤ u) :
    ∀ᶠ p in rareIteratedLimit, X p.1 (ρ p.2) ≤ u := ht.eventually h

theorem vary_tested_sub {a : ∀ n, Spot W (χ n) q L B} (h : Spot.VaryReadings a K) :
    Spot.VaryTests a K := by
  intro ρ hρ _
  have ht : Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit := by
    refine tendsto_def.2 fun s hs => ?_
    rw [← Filter.eventually_mem_set,Filter.eventually_curry_iff] at hs ⊢
    exact hs.mono fun _ he => hρ.tendsto_atTop.eventually he
  refine ⟨id,strictMono_id,?_⟩
  refine ⟨⟨h.γ,h.delay,h.phase.comp hρ.tendsto_atTop,h.l,h.α,h.pos,
    h.c,h.nonnegative,h.upper,?_,?_⟩⟩
  · intro i
    exact seg_sub_mark (fun j n => (a n).marks h.pos (h.l.probe i).asLp j) ht (h.marked i)
  · intro i ε hε
    exact seg_sub_light (fun j n => (a n).observation h.pos (h.l.probe i).asLp j) ht (h.light i ε hε)

namespace VaryChosen
variable {F : ℕ → ℝ → Probes}
    (h : ∀ i, VaryChosen W (χ i) m L B K T e i (F i) (v i))
include h

theorem grows : Tendsto (length v) atTop atTop :=
  tendsto_atTop_mono (fun n => (h n).size) tendsto_natCast_atTop_atTop

theorem points : PointEstimates v e.f (min e.z 1) e.c := by
  intro C _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with i hi
  intro j hj x hx z hz y w hyw
  apply (h i).estimates j hj x hx z hz y w
  exact hyw.trans (mul_le_mul_of_nonneg_right
    (hi.trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

theorem faint (hmv : MovingProbes m) : Faint v := by
  intro α ha hα i j hij k
  let C := Real.exp (2*j)
  have he : Tendsto (fun n => C*(tiny (length v n)^496/2)*‖k.asLp‖*‖k.asLp‖) atTop (𝓝 0) := by
    simpa only [zero_pow (show (496:ℕ) ≠ 0 by decide),zero_div,mul_zero,zero_mul,Function.comp_def]
      using (((((tiny_zero.comp (grows h)).pow 496).div_const 2).const_mul C).mul_const
        ‖k.asLp‖).mul_const ‖k.asLp‖
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) he
  exact (shift_mean (h n).origin hmv ha hα hij k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((h n).first j)
      (Real.exp_pos _).le) (norm_nonneg _)) (norm_nonneg _))

end VaryChosen
end Critical.Shield.Alarm.Selection
