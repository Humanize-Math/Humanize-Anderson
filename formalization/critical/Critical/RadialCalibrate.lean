import Critical.RadialOpened
import Critical.RadialTail
import Critical.RadialHistory

/-! Selection of the initial experiments and one lower dyadic cutoff
for every strip of every longer experiment. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialCalFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan


namespace Vary
open MeanPath Shooting
variable {b : MassBox φ} {i : Cutoff} {n k : ℕ} {A : ℝ}
  {t : Launch W i b}
  {c : ℕ → ℝ → Course (Space Ω) m}
  {D : Set ℝ}


def MeasuredFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (u B J A : ℝ) (b : MassBox φ)
    (f : ∀ i, Option (Launch W i b)) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∃ t : Launch W i b, f i = some t ∧ t.Measured m 2 B J A

theorem choose_measured {u : ℝ}
    (h : ∀ᶠ i in Cutoff.approach u, ∃ t : Launch W i b, t.Measured m 2 B J A) :
    ∃ f, MeasuredFamily W φ m u B J A b f := by
  classical
  refine ⟨fun i => if hh : ∃ t : Launch W i b, t.Measured m 2 B J A then some hh.choose else none,?_⟩
  filter_upwards [h] with i hi
  exact ⟨hi.choose,dif_pos hi,hi.choose_spec⟩

theorem calibrate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (u : ℝ) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), β ≤ 10*q.δ → q.δ ≤ β →
      Family m → 103 < m.H → ∀ᶠ l in atTop, ∀ᶠ R in atTop,
        ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧ 1 ≤ b.M ∧
          (∀ i, b.time i = micro (2+1) B i) ∧
          ∀ᶠ J in atTop, PositiveLimit W φ m 2 B J (rateAt l) →
            let A := (rateAt l).height φ β J
            6*b.B ≤ A ∧ b.M < J ∧ (∃ f, MeasuredFamily W φ m u B J A b f) ∧
              ∀ᶠ k in atTop, 30/β ≤ scale k ∧ Control W φ m 2 B J b.B A k := by
  filter_upwards [starting (β := β) W φ u,eventually_gt_atTop 0] with B hs hb
  intro q m hd hδ d hh
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_tail W φ m 2 (by norm_num) d hb hT] with l hl
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_gt_atTop 0] with R hr hp
  obtain ⟨b,hb',he,hM,ht⟩ := shooting_box φ (by norm_num : (0:ℝ) ≤ 2) hb hp 1
  refine ⟨b,hb',he,hM,ht,?_⟩
  filter_upwards [eventually_gt_atTop b.M,large_height φ (rateAt l) q.beta (2*b.B)] with J hJ hA
  intro hres
  obtain ⟨e,h,hmean⟩ := hl J hres
  have hR : 100*(radialPrice m P (rateAt l)+1) < b.B := by rw [he]; exact hr
  have ht' := physical_launch hd (hs q) hb d hh hK hk' hT h (hmean K hm)
    b hb' ht hJ hR (by linarith only [hA,b.pos.1])
  refine ⟨by linarith only [hA,b.pos.1],hJ,choose_measured ht',?_⟩
  obtain ⟨T,hT'⟩ := eventually_atTop.mp
    (radial_bound (by norm_num) hb d hh hK hk' hT h (hmean K hm))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (30/β)),
    scale_tendsto.eventually (eventually_ge_atTop T)] with k h₁ h₂
  exact ⟨h₁,fun a ha hrec => hT' _ (h₂.trans ha) a rfl hrec _ hR⟩

end Vary
end Critical.Shield.Method
