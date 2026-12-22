import Critical.RadialAssembly
import Critical.RadialCutoff

/-! Order of choices at the physical cutoff. No rate or shooting budget
depends on the terminal mass width. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialOpeningFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))



namespace Vary
open MeanPath Shooting

theorem large_height (φ : UnitTorusMollifier) (rates : Contact.Rates)
    (hβ : 0 < β) (R : ℝ) : ∀ᶠ J in atTop, 4*R ≤ rates.height φ β J := by
  filter_upwards [eventually_ge_atTop (4*R),eventually_ge_atTop (0:ℝ)] with J hJ hj
  apply le_max_of_le_left
  exact hJ.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one))

theorem opening (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (u : ℝ) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), β ≤ 10*q.δ → q.δ ≤ β →
      Family m → 103 < m.H → ∀ᶠ l in atTop, ∀ᶠ R in atTop,
        ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧ 1 ≤ b.M ∧
          (∀ i, b.time i = micro (2+1) B i) ∧
          ∀ᶠ J in atTop, LocalResidual W φ m 2 B J (rateAt l) →
            ∀ᶠ i in Cutoff.approach u, ∃ t : Launch W i b,
              t.Measured m 2 B J ((rateAt l).height φ β J) := by
  filter_upwards [starting (β := β) W φ u,eventually_gt_atTop 0] with B hs hb
  intro q m hd hδ d hh
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_local W φ m 2 d hb hT] with l hl
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_gt_atTop 0] with R hr hp
  obtain ⟨b,hb',he,hM,ht⟩ := shooting_box φ (by norm_num : (0:ℝ) ≤ 2) hb hp 1
  refine ⟨b,hb',he,hM,ht,?_⟩
  filter_upwards [eventually_gt_atTop b.M,large_height φ (rateAt l) q.beta b.B] with J hJ hA
  intro hres
  obtain ⟨e,h,hmean⟩ := hl J hres
  exact physical_launch hd (hs q) hb d hh hK hk' hT h (hmean K hm)
    b hb' ht hJ (by rw [he]; exact hr) hA

end Vary
end Critical.Shield.Method
