import Critical.SpatialRestartFourthUnion


noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialQuarticFitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialQuarticFitProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 275000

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


variable {J θ : ℝ} {ζ₀ : Depth}



open Quartic
variable {σ D : ℝ}

theorem soft_joint (hr : ScarceAt (bump ζ₀) W₀ φ m L B J K)
    (hp : Quartic.Concentrated ζ₀ W₀ φ m L B J K) :
    SoftJoint ζ₀ W₀ φ m L B J K := by
  intro C ε η hC hε hη
  have hold := hr.joint_resolved hC hη
  obtain ⟨γ,hγ,hh⟩ := hr
  let σ := min (ε/16) (1/100)
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ' : σ ≤ 1/100 := min_le_right _ _
  have hs : 8*σ < ε := by linarith only [hε,show σ ≤ ε/16 from min_le_left _ _]
  obtain ⟨γ₁,hγ₁,he⟩ := hp hσ hσ'
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta (lt_min hγ hγ₁)
  obtain ⟨D,hD,hd⟩ := he o (ho.trans (min_le_right _ _)) (le_refl 0)
  have hθ : 0 < σ/(2*D) := div_pos hσ (by linarith)
  obtain ⟨p⟩ := Flexible.threshold o q 0 hθ
  obtain ⟨H,hrare⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ (ho.trans (min_le_left _ _)) p.positive p.unit p.large
  have hx := course_power W₀ o q (2*C) (H*priceFactor o q 0) q.setup.potential 0 hσ hσ' hs hD
  filter_upwards [hrare,hd,hold,hx,face_large q.beta,eventually_ge_atTop (2:ℝ)]
    with M hr₀ hd₀ ho₀ hx₀ ht hm
  intro a j t hM ha hf hp' hn
  subst M
  obtain ⟨G,hG,ch⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hpE,hg⟩ := critical_growth ch p hθ (hr₀ rfl ha hf hp' hn)
  obtain ⟨F,hF,hpF,hf'⟩ := hd₀ rfl ha hf hp' hn
  obtain ⟨T,hT,hpT,ht'⟩ := ho₀ rfl ha hf hp' hn
  refine ⟨E ∪ (F ∪ T),hE.union (hF.union hT),
    (measureReal_union_le _ _).trans ((add_le_add hpE
      ((measureReal_union_le _ _).trans (add_le_add hpF hpT))).trans (three_cost ζ₀ hm)),?_⟩
  intro z hz G' hG' R hR f hu hf₁ hsize
  have hE' : z ∉ E := fun he => hz (.inl he)
  have hF' : z ∉ F := fun he => hz (.inr (.inl he))
  have hT' : z ∉ T := fun he => hz (.inr (.inr he))
  refine ⟨?_,ht' z hT' hG' R hR f hu hf₁ hsize⟩
  obtain ⟨hu₁,hu₂⟩ := solved_cost hG' R hR f hu hf₁
  exact hx₀ ch rfl (record_micro ha) (face_ceiling ha hf) (bare_of_origin ha.origin z)
    ⟨R f,hR.inDomain f⟩ hu₁ hu₂ (hg z hE' _) (hf' z hF')

theorem soft_power (hr : ScarceAt (bump ζ₀) W₀ φ m L B J K)
    (hp : Quartic.Concentrated ζ₀ W₀ φ m L B J K) :
    SoftPower ζ₀ W₀ φ m L B J K :=
  SoftJoint.power (soft_joint hr hp)

end Critical.Shield.Spatial.Deep
