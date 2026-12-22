import Critical.AlarmMaskEnvelope
import Critical.AlarmRawPaths

/-! Hypotheses about the actual observed field and marked second
moment are independent of which inverse and which right hand side is
later selected for the weak equation. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {J : ℝ} {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
    {bad : ℕ → ℕ → Set (Space Ω)} {hr : ∀ n, (v n).p.Origin W φ L B}

theorem Series.Envelope.moved {x : Series v z} {α : ℝ} {ha : 0 < α}
    (hf : x.Envelope ha h) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z) (hα : α ≤ 1/4) (d : ℕ) (f : EuclideanRealL2) :
    x.Moved d f h := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period sp.large (fun n => (hr n).high)
  obtain ⟨ρ,hρ,hh⟩ := hf.identify hr hp hj
  let a := (x.sub hρ).testing (hp.comp hρ.tendsto_atTop)
    (hj.comp hρ.tendsto_atTop) d ha.le
  have b : (x.sub hρ).Aligned d a := ⟨ha,fun _ => rfl⟩
  exact ⟨ρ,hρ,a,false,⟨b.moving (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
    (hg.sub hρ) (sp.sub hρ) hα (hh d) f⟩⟩

def ByReadings (hr : ∀ n, (v n).p.Origin W φ L B) (F : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop :=
  ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω → ∀ (x : Series (v ∘ ρ) ω),
    (∃ (α : ℝ) (ha : 0 < α), α ≤ 1/4 ∧ x.Envelope ha h) ∧
    ∃ (σ : ℕ → ℕ) (hs : StrictMono σ), Nonempty ((x.sub hs).Marked J)

theorem ByReadings.byMasks (b : ByReadings hr F X bad J)
    (hl : Tendsto (length v) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v) : ByMasks hr F X bad J := by
  constructor
  · intro ρ ω h h₀ hc x _ g _ _
    obtain ⟨_,_,hα,he⟩ := (b ρ ω h h₀ hc x).1
    exact he.moved (fun n => hr (ρ n)) (hj.comp h₀.mono.tendsto_atTop)
      (hg.sub h₀.mono) (hc.sparse hl h₀.mono) hα 0 g
  · intro ρ ω h h₀ hc x _ e _
    obtain ⟨⟨_,_,hα,he⟩,hM⟩ := b ρ ω h h₀ hc x
    have hu := he.moved (fun n => hr (ρ n)) (hj.comp h₀.mono.tendsto_atTop)
      (hg.sub h₀.mono) (hc.sparse hl h₀.mono) hα
    exact ⟨hu 0 _,fun _ => ⟨hM,(Eventually.of_forall fun j => hu (j+1) _).frequently⟩⟩

theorem steps_of_later (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (hm : ∀ n, ¬ (v n).site.microscopic) :
    Tendsto (fun n => (v n).j) atTop atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  let G := (1+q.setup.g)^(K+1)
  have he := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hl
  have hz := he.mul_const (Real.sqrt G)
  rw [zero_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra! h
  apply hm n
  have hs := Direct.few_steps (hr n) (le_of_lt h)
  rw [← (hr n).at_start,(v n).p.r.start] at hs
  have hL : 0 ≤ (v n).p.i.length^(-20:ℝ) :=
    Real.rpow_nonneg (v n).p.i.length_pos.le _
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hL).trans ?_
  rw [Real.sqrt_mul (by exact pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _),← mul_assoc]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hn.le

end Critical.Shield.Alarm

