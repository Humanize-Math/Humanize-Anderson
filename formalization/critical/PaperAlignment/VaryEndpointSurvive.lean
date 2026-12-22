import PaperAlignment.VaryEndpointCubic
import PaperAlignment.VaryEndpointGrid
import Critical.ReadInputs

/-! Simultaneous choice of the clipping, short scale and expansion witnesses
for genuine moving matrices. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance matrixSurviveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


open Method.Vary.MatrixStart Shooting
variable {φ W u d} [StandardBorelSpace Ω] [Nonempty Ω]
  {x : ℕ → VaryEndpoint.Frame}

theorem MatrixInputs.certificates
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (h : MatrixInputs φ W u d atTop x) (hα : 0 < α) (hα' : 20*α ≤ 1)
    (hu : d.s.β ≤ 1/100000000) (hp : 63 ≤ d.power) (hT : TalentiSharpSobolev4) :
    ∃ (s : Seed.Plan d.s.β) (m : Method s.setup) (B J A D : ℝ) (k : ℕ) (I : ℕ → Interval),
      Certified φ W d s m B J A ∧ (∀ n, (I n).1 < (I n).2) ∧
        ∀ᶠ n in atTop, ∀ z ∈ points (I n), Verified φ W m B J A D α k (x n) z := by
  have hL : (0:ℝ) < 2 := by norm_num
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hclip₆₄,hB,hseed,hc⟩ := (h.and_eventually
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and ((fixed_range φ W d hL.le hp).and
      ((seed_range (β := d.s.β/2) φ (Seed.copy W 0) hL.le).and
        (Alarm.OffBall.clipping W φ hH))))).exists
  have hb := hB.positive
  obtain ⟨K,hK,hm,hm',hk⟩ := extended_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hruns,hscarce,hhalf⟩ := (ht.and_eventually
    ((Spatial.all_scarce W φ m 2 (by norm_num) g hh hb hclip₆₄ hδ hu hT).and
      (uniform_closed W φ m.half 2 (by norm_num) g.half hb hT))).exists
  obtain ⟨_,b,_,_,_,_,hJ⟩ := hruns.exists
  obtain ⟨J,hj,h₁',hsize⟩ := (hJ.and_eventually
    ((large_height φ (rateAt l) s.half.beta (2*b.B)).and
      (large_height φ (rateAt l) s.beta (2*b.B)))).exists
  obtain ⟨e,hehalf,_⟩ := hhalf J
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hrange := Method.Half.range hehalf hseed hd h₁'
  have hs := hrange.bounds (by norm_num) hb g (by positivity) hh₀ hT hh hK hk' hm
  have hc' := certify hα hd hb g hrange hs (hscarce J) le_rfl hsize (hB.available s m ha)
  obtain ⟨a,_,_,_,_,_,hl,_,hwalk⟩ := hj 1
  obtain ⟨D,hD,hk⟩ := verify hw hα hα'
    (show 5*b.B ≤ 4*(2*b.B) from by linarith only [b.pos.1]) hl hwalk
  obtain ⟨k,hn⟩ := hk.exists
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hn
  have hex : ∀ n : ℕ, ∃ I : Interval, I.1 < I.2 ∧ (n₀ ≤ n →
      ∀ z ∈ points I, Verified φ W m B J (4*(2*b.B)) D α k (x n) z) := by
    intro n
    by_cases hn' : n₀ ≤ n
    · obtain ⟨I,hI,hv⟩ := h₀ n hn'
      exact ⟨I,hI,fun _ => hv⟩
    exact ⟨(0,1),zero_lt_one,fun h => False.elim (hn' h)⟩
  choose I hI hI' using hex
  exact ⟨s,m,B,J,_,D,k,I,hc',hI,(eventually_ge_atTop n₀).mono hI'⟩

end Critical.Trajectory.Chart
