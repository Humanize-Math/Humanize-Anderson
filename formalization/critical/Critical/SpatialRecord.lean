import Critical.SpatialCellTest

/-! The estimates for a single face require only the actual
admissible record. Its logarithmic length may lie anywhere
between the current scale and twice that scale. -/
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

theorem record_schedule (h : Method.AdmissibleRecord W₀ φ q m L B J a) :
    Schedule W₀ a (ticks a) a.i.length ∧ β ≤ 10*q.setup.δ := by
  obtain ⟨N,p,r,h,_,_,hd,_,_,_,rfl⟩ := h
  have hn := h.good.2.1.1
  refine ⟨⟨micro_bottom h.hl h.hb h.bottom h.high,h.low,h.high,hn,?_,
    Nat.floor_le p.i.length_pos.le,?_⟩,hd⟩
  · have hh : 0 < ⌊p.i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show 1 ≤ ⌊p.i.length⌋₊ from hh)
  · intro j z
    let hG := matrixCube_of_upper p.symm p.cube
    exact Sync.update hn (matrixHeat p.G hG)
      (Seed.sample φ (Seed.copy W₀ 0) B p.i p.c (matrixKinetic p.G hG)) W₀ m r j z

theorem record_channel (h : Method.AdmissibleRecord W₀ φ q m L B J a)
    (hf : Face a t j) (hs : Small (2*Real.exp (-β*(a.i.length/2)))) :
    ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)),
      Channel a W₀ j (Real.exp t) a.i.length hG := by
  obtain ⟨hp,hd⟩ := record_schedule h
  obtain ⟨hv,hr,ht⟩ := face_times hf
  obtain ⟨G,hG,_,ha⟩ := h.origin.represent j
  have hu : Real.exp t ≤ Real.exp (-β*(a.i.length/2)) :=
    ht.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by linarith only [hp.right]) (neg_nonpos.mpr q.beta.le)))
  refine ⟨G,hG,hp,hd,hf.bound,ha,?_,hr,?_,Real.exp_pos _,principal h.origin,
    fun z => prepared h.origin z hf.bound (Real.exp_pos _),?_⟩
  · exact (a.r.first j hf.bound).trans hv
  · exact hs.shrink (by positivity)
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  · intro r s h₁ h₂ h₃
    exact Spatial.retain h.origin hd hf.bound h₁ h₂ (h₃.trans hr)

theorem freeze (h : Method.AdmissibleRecord W₀ φ q m L B J a)
    (hf : Face a t j) (ha : y.a = a.a) (hb : y.b = a.pre j) (ht : y.S = Real.exp t ^ 2) :
    Frozen a j (Real.exp t) y := by
  obtain ⟨hp,_⟩ := record_schedule h
  refine ⟨hb,ha,ht,?_⟩
  intro z
  rw [hb]
  exact prepared h.origin z hf.bound (Real.exp_pos _)
    ((div_le_self (a.r.pos _).le (one_le_pow₀ hp.one)).trans (face_times hf).1)

theorem face_large (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, Small (2*Real.exp (-β*(M/2))) :=
  (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually (face_small hβ)

end Critical.Shield.Spatial
