import PaperAlignment.VaryEndpointRoots
import PaperAlignment.VaryEndpointSurvive
import PaperAlignment.WaveBareTensor
import PaperAlignment.SingleWaveRead

/-! The same admissible paths yield the detector and all the physical
experiments needed to read the corrected parameter of a cluster law. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance endpointMeterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

open Method Method.MeanPath Method.Vary Method.Vary.MatrixStart Shooting
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α u : ℝ} {d : LocalPlan (α/2)} {j : ℕ}

structure MatrixMeter (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (α : ℝ) (j : ℕ) where
  d : LocalPlan (α/2)
  hb : d.s.b = Single.b j
  hβ : d.s.β = Single.beta j
  hi : d.s.ι = Single.iota j
  hn : d.s.n = 25001
  s : Seed.Plan d.s.β
  m : Method s.setup
  B : ℝ
  J : ℝ
  A : ℝ
  g : Alarm.Family m
  seeds : SeedRange φ (Seed.copy W 0) d.s.β 2 B
  available : ∀ᶠ k in atTop, ∀ p : Record.Point (scale k) 2, Available W φ d s m p B
  survey : ∃ (r : Contact.Rates) (e : TailRange) (H : ℝ),
    Tilt.Data W φ m 2 B J A r e H
  hr : ∀ᶠ R in atTop, ∀ᶠ K in atTop, AtWave W φ m B K R

variable [StandardBorelSpace Ω] [Nonempty Ω] {x : ℕ → VaryEndpoint.Frame}

theorem MatrixInputs.meters
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (h : MatrixInputs φ W u d atTop x) (hα : 0 < α) (hα' : 20*α ≤ 1)
    (hu : d.s.β ≤ 1/100000000) (hp : 63 ≤ d.power) (hT : TalentiSharpSobolev4)
    (h₁ : d.s.b = Single.b j) (h₂ : d.s.β = Single.beta j)
    (h₃ : d.s.ι = Single.iota j) (h₄ : d.s.n = 25001) :
    ∃ (a : MatrixMeter φ W α j) (r : Rules) (D : ℝ) (k : ℕ) (I : ℕ → Interval),
      Certified φ W a.d a.s a.m a.B a.J a.A ∧ (∀ n, (I n).1 < (I n).2) ∧
        ∀ᶠ n in atTop, ∀ z ∈ points (I n), Rooted φ W a.m a.B a.J a.A D α r k (x n) z := by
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
  obtain ⟨D,hD,hk⟩ := rooted_bands hw hα hα'
    (show 5*b.B ≤ 4*(2*b.B) from by linarith only [b.pos.1]) hl hwalk
  obtain ⟨k,hn⟩ := hk.exists
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hn
  have hex : ∀ n : ℕ, ∃ I : Interval, I.1 < I.2 ∧ (n₀ ≤ n →
      ∀ z ∈ points I, Rooted φ W m B J (4*(2*b.B)) D α (observe W φ m B J b.B a) k (x n) z) := by
    intro n
    by_cases hn' : n₀ ≤ n
    · obtain ⟨I,hI,hv⟩ := h₀ n hn'
      exact ⟨I,hI,fun _ => hv⟩
    exact ⟨(0,1),zero_lt_one,fun h => False.elim (hn' h)⟩
  choose I hI hI' using hex
  let y : MatrixMeter φ W α j :=
    ⟨d,h₁,h₂,h₃,h₄,s,m,B,J,4*(2*b.B),g,hB.seeds,hB.available s m ha,
      ⟨rateAt l,e,|m.badRate|+12,hd,hseed,h₁',hehalf,hs⟩,wave_family g hh hb hδ hu⟩
  exact ⟨y,observe W φ m B J b.B a,D,k,I,hc',hI,(eventually_ge_atTop n₀).mono hI'⟩

end Critical.Trajectory.Chart
