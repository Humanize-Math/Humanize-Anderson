import PaperAlignment.FiniteFourierOrigin
import PaperAlignment.ClockUniform
import Critical.ClockObservedMeasure

/-! Propagation of the explicit finite part into the moving-scale reading.
The torus and the physical anchor share the same constant. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology
set_option maxHeartbeats 450000
variable (m : UnitTorusMollifier)

theorem uniform_part_explicit :
    ∀ᶠ N in atTop, ∀ {M t δ D : ℝ} {Q G : KineticMatrix},
      N ≤ M → Window N (Real.exp (t+M)) → δ ≤ 1/100 →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ →
      HasSum (lattice m (Real.exp (-M)) (Real.exp (2*t)) Q)
        (sumZ m (Real.exp (-M)) (Real.exp (2*t)) Q) ∧
      |sumZ m (Real.exp (-M)) (Real.exp (2*t)) Q - (D*(t+M)+D*(profilePart m / 2))| ≤
        allowance m (profilePart m / 2) * N^(-δ) := by

  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (8*m.radius)]
    with N hn hx
  intro M t δ D Q G hm hw hd hQ hG hD h₁ h₂
  have hp : N ≤ Real.exp M := by linarith only [hm,Real.add_one_le_exp M]
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 2/Real.sqrt N ≤ 1/32 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  obtain ⟨hz,ha⟩ := matrix_part_explicit m (Real.exp_pos M) (hx.trans hp) hw.positive
    (hw.sizes (by linarith only [hn]) hp) (by positivity) he hQ hG hD h₁ h₂
  have hb := ha.trans (hw.rate m (by linarith only [hn]) hp hd (profilePart m / 2))
  have hh : ((Real.exp M)⁻¹*Real.exp (t+M))^2 = Real.exp (2*t) := by
    rw [← Real.exp_neg,← Real.exp_add,show -M+(t+M) = t by ring,sq,← Real.exp_add,two_mul]
  rw [hh,← Real.exp_neg] at hz hb
  rw [Real.log_exp,mul_add D (t+M)] at hb
  exact ⟨hz,hb⟩


end Critical.TwoLoop.Return.FinitePart
end
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return
open TwoLoop.Return.FinitePart

theorem finite_readings_explicit (m : UnitTorusMollifier) :
    ∃ K₀ : ℝ, ∀ᶠ N in atTop, ∀ K ≥ K₀, ∀ δ ∈ Ioc (0:ℝ) (1/100),
      Calibrate m (profilePart m / 2) N K δ := by
  let B := profilePart m / 2
  have hB := uniform_part_explicit m
  refine ⟨max (6*Return.allowance m B) (6*(4+|B|)),?_⟩
  filter_upwards [hB,eventually_ge_atTop (4096^2:ℝ)] with N hu hn
  intro K hk δ hd M β J e x hm hb hx he hw
  obtain ⟨ha,hk'⟩ := max_le_iff.mp hk
  have hK : 1 ≤ K := by linarith only [hk',abs_nonneg B]
  have hp : 1 ≤ N := by linarith only [hn]
  have h₀ := zero_lt_one.trans_le hp
  have h₁ := hm.trans_eq he.length.symm
  obtain ⟨hq,he',_⟩ := he.bounds hx hb h₀ hm
  obtain ⟨Q,hQ,hc⟩ := hw.expansion
  obtain ⟨_,hz⟩ := hu h₁ hw.times hd.2 hQ (hx.strip_cube h₀ hm) e.hD he' he.leading
  refine ⟨?_,?_,cubic_of_low hn h₁ hd.1 hd.2 hk' hw.times hq he' ?_ hc,hw.trace,hw.observe⟩
  · exact (microscopic_time hp h₁ hd.2 hw.times).2.trans
      (le_mul_of_one_le_left (Real.log_nonneg hp) hK)
  · change |e.D*B| ≤ K
    rw [abs_mul,abs_of_pos e.hD]
    exact (mul_le_of_le_one_left (abs_nonneg _) he').trans
      (by linarith only [hk',abs_nonneg B])
  exact hz.trans (by linarith only
    [mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg h₀.le (-δ))])

end Critical.Trajectory
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance explicitReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
open Trajectory (Rules)
open TwoLoop.Return.FinitePart
variable {rates : Contact.Rates} {tail : TailRange}

theorem timed_reading_explicit (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (hβ : β ≤ 1) (R : ℝ) :
    ∃ K₀ : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 →
      (∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) →
      (∀ᶠ N in atTop, TimedTrees W φ m B J R N r rates) →
      ∀ᶠ N in atTop, SingleReading W φ m B J R N r (profilePart φ / 2) := by
  obtain ⟨K₁,h₁⟩ := Trajectory.original_estimate φ (Seed.copy W 0)
  let C := profilePart φ / 2
  obtain ⟨K₂,h₂⟩ := Trajectory.finite_readings_explicit φ
  refine ⟨max 2 (max K₁ K₂),?_⟩
  intro r hk hd hg hm
  obtain ⟨hk₀,hk₁,hk₂⟩ := (show 2 ≤ r.K ∧ K₁ ≤ r.K ∧ K₂ ≤ r.K by
    simpa only [max_le_iff] using hk)
  have ht := (tendsto_rpow_neg_atTop r.power).const_mul r.K
  rw [mul_zero] at ht
  filter_upwards [hg,hm,Gauge.TreeData.operator h hb d hj r hd,h₁,h₂,
    ht.eventually (ge_mem_nhds zero_lt_one),Trajectory.operator_readings φ (Seed.copy W 0) J,
    eventually_ge_atTop (4:ℝ)] with N hG hM hO hf hc htime hv hn
  intro L Q M s x hl hu hq hq' hx ha hmn hnm
  obtain ⟨p,hp,ht⟩ := hM s hl hu hq hq' hx ha hmn hnm
  have hy := mul_neg_of_neg_of_pos (neg_lt_zero.mpr q.beta)
    (by linarith only [hn,hl,hq] : 0 < Q)
  obtain ⟨e,he,ho,te⟩ := hO hl hu hx (hG.inward s hl hx) ha hy p hp
  have hlw := hf r.K hk₁ r.δ ⟨r.power,hd⟩ htime hl hβ hx he
    (hv hl hβ hx he r.basic.1 ⟨r.power,hd⟩ ho)
  have hm' := hc r.K hk₂ r.δ ⟨r.power,hd⟩ hl hβ hx he hlw
  have hn' : 1 ≤ N := by linarith only [hn]
  have hM' : 2 ≤ M := by linarith only [hn,hnm]
  have hM₀ : 0 < M := by linarith only [hM']
  have hs := (Trajectory.microscopic_time hn' (hl.trans_eq he.length.symm) hd hlw.times).2
  have ht' := Real.log_le_log (zero_lt_one.trans_le hn')
    (hnm.trans (by nlinarith only [hM'] : 2*M ≤ M^2))
  rw [Real.log_pow,Nat.cast_ofNat] at ht'
  refine ⟨e.adjust C,⟨he.length,he.clock,he.variance⟩,?_,rfl,te.trans ht⟩
  exact hm'.restrict (zero_le_one.trans r.basic.1) le_rfl hM₀ hmn r.power
    ((hs.trans ht').trans (mul_le_mul_of_nonneg_right hk₀
      (Real.log_nonneg (by linarith only [hM']))))

end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Trajectory
open Filter Set Chart FixedMass TwoLoop Body Modes
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology ContDiff
set_option maxHeartbeats 350000

theorem clock_uniform_explicit (φ : UnitTorusMollifier) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ δ ∈ Ioc (0:ℝ) (1/100),
      ∀ᶠ N in atTop, ∀ {L β J : ℝ} {x : Body} {e : Endpoint},
        N ≤ L → L ≤ 4*N → β ≤ 1 → Body.Safe β J L x → Body.AtPoint e L x →
        LowerReading φ e x K N δ →
        |clockError e x L (5/8 - profilePart φ / 2)| ≤ Endpoint.charge (max K 128) * N^(-δ) := by
  obtain ⟨M,hm⟩ := finite_readings_explicit φ
  refine ⟨max M 1,?_⟩
  intro K hk δ hδ
  obtain ⟨hmk,hk₁⟩ := max_le_iff.mp hk
  filter_upwards [hm, RangeOK.eventually hk₁ (le_max_left K 128) hδ.1
    (by linarith only [hδ.2])] with N hn hr
  intro L β J x e
  exact Calibrate.single (hn K hmk δ hδ) hk₁ hr

end Critical.Trajectory
end

