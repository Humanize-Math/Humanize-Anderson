import Critical.SpatialMaskPackets
import Critical.ResetAvailable

/-! A bounded number of dyadic levels see an earlier mask near
any given point. The proof uses the stopped trajectory only. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}

open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}

theorem face_nonpos (hf : Face a T j) : T ≤ 0 := by
  refine hf.inside.2.trans (Real.log_nonpos (Real.sqrt_nonneg _) ?_)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ (min_le_right (j+1) a.r.k)⟩

theorem flagged_few (h : PeelControl Wn φ q m 2 B J rates e)
    (hb : 0 < B) (d : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) (hR : 0 < R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ M in atTop,
      ∀ (v : Method.Vary.Gauge Wn φ m B M) {u : Trajectory.Body} {j : ℕ} {T : ℝ},
      Trajectory.Body.Safe β J M u → Face (v.sample u) T j → priorSafe (v.sample u) P j →
      withinCap (v.sample u) P (rates.height φ β J*(v.sample u).i.variance) j →
      Few (supply P) (flagged (v.sample u) Wn j T R) (v.sample u).i.length H := by
  obtain ⟨D,hd,hs⟩ := sites Wn φ m d.profiles (by norm_num : (0:ℝ) ≤ 2+1) hb
  obtain ⟨κ,hκ,hq⟩ := quiet_masks h (by norm_num) hb d hc hT hh hk hK hk'
  obtain ⟨n,hn⟩ := steps_separate ((D+R+3)*Real.sqrt R) (aperture_pos hκ)
  refine ⟨limitCount n (κ/2),by unfold limitCount; positivity,?_⟩
  filter_upwards [hs,hq,mask_budget (Ω := Ω) q R hκ,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (separationCount (κ/2):ℝ)] with M h₁ h₂ h₃ hm hm'
  intro v u j T hu hf hp hw
  have he := v.at_length u
  have ha := v.valid hu
  have hv : (v.sample u).N = M := rfl
  have hb' := (Reset.actual_schedule v u).bottom
  rw [hv.trans he.symm] at hb'
  have hg := mask_packets hf.bound hR hd hκ (h₁ hv ha.origin)
    (h₂ he ha j hf.bound hp hw) (h₃ he (by rw [hv]; exact v.pos.le) hv.le) T
  exact hg.few (face_nonpos hf) hb' (hm.trans_eq he.symm) (half_pos hκ)
    (hm'.trans_eq he.symm) (fun _ _ _ a => a.1) (hn T)

end Critical.Shield.Spatial
