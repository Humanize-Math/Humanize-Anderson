import Critical.SpatialRange

/-! The gauge used at an integer switch provides a channel at
every physical face, including both endpoints of the mesh. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

variable {J : ℝ} {y : Contact (Space Ω) β}
  {X : Trajectory.Body}

theorem face_times (h : Face a t j) :
    a.r.t j ≤ Real.exp t^2 ∧ Real.exp t^2 ≤ (1+10*q.setup.δ/2)*a.r.t j ∧
    Real.exp t ≤ Real.exp (-β*a.N) := by
  let v := a.r.onArc h.bound h.inside
  have he : time v.s = Real.exp t^2 := by change Real.exp (- -t)^2 = _; rw [neg_neg]
  refine ⟨v.before.trans_eq he,he.ge.trans v.after,?_⟩
  apply (sq_le_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp
  rw [sq (Real.exp (-β*a.N)),← Real.exp_add,show -β*a.N + -β*a.N = -2*β*a.N by ring]
  exact he.ge.trans v.short

theorem face_data (s : Method.Vary.Gauge W₀ φ m B M) (hx : Trajectory.Body.Safe β J M X)
    (hf : Face (s.sample X) t j) (hy : Solution (s.sample X) j t y)
    (hs : Small (2*Real.exp (-β*M))) :
    Real.exp (-3*M) ≤ (s.sample X).τ ∧
    Frozen (s.sample X) j (Real.exp t) y ∧
    ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)),
      Channel (s.sample X) W₀ j (Real.exp t) M hG := by
  have h := (s.valid hx).origin
  have hp := actual_schedule s X
  have hb := s.start X
  obtain ⟨hv,hr,ht⟩ := face_times hf
  have hm := Real.exp_pos t
  refine ⟨terminal_micro hb.hb hb.hl hb.bottom (s.at_length X),
    ⟨hy.phase,hy.symbol,?_,?_⟩,?_⟩
  · rw [← hy.time]; rfl
  · intro z
    rw [hy.phase]
    exact prepared h z hf.bound hm ((div_le_self ((s.sample X).r.pos _).le
      (one_le_pow₀ hp.one)).trans hv)
  · obtain ⟨G,hG,_,ha⟩ := h.represent j
    refine ⟨G,hG,hp,s.step,hf.bound,ha,?_,hr,?_,hm,principal h,
      fun z => prepared h z hf.bound hm,?_⟩
    · exact ((s.sample X).r.first j hf.bound).trans hv
    · exact hs.shrink (by positivity)
        (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    · intro r u h₁ h₂ h₃
      exact Spatial.retain h s.step hf.bound h₁ h₂ (h₃.trans hr)

theorem face_small (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, Small (2*Real.exp (-β*M)) := by
  have he : Tendsto (fun M => 2*Real.exp (-β*M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hβ)).const_mul 2
  have hh := he.const_mul (2*Real.pi)
  rw [mul_zero] at hh
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds zero_lt_one)] with M h₁ h₂
  exact ⟨by positivity,h₁.le,h₂.le⟩

end Critical.Shield.Spatial
