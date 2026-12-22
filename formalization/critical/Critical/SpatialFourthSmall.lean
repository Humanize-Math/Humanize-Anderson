import Critical.SpatialFourthJoint

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthSmallProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


variable {J : ℝ}

theorem ScarceAt.fourth_joint (h : ScarceAt W₀ φ m L B J K) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ D*L → Real.exp t^2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ D*L →
          Fourth.Charge u a.τ (Real.exp t^2) M (Real.exp (ε*M)) L := by
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  have hθ := (show 0 < ε/13 by positivity)
  obtain ⟨p⟩ := Flexible.threshold o q ξ hθ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  filter_upwards [hs,Flexible.joint (W₀:=W₀) o q H hξ hA hθ D p,face_large q.beta]
    with M hrare hm ht
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := hm h rfl (record_micro ha) (hrare rfl ha hf hp hn)
  rw [show 13*(ε/13) = ε by ring] at he
  exact ⟨E,hE,hp',fun z hz => he z hz (bare_of_origin ha.origin z)⟩

theorem ScarceAt.joint_resolved (h : ScarceAt W₀ φ m L B J K) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (R : UnitTorusOperator),
          IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R →
          ∀ f : UnitTorusL2, ‖R f‖ ≤ Real.exp t^2*C → ‖f‖ ≤ C →
            (∀ᵐ x ∂ν, ‖f x‖ ≤ C/Real.exp t^2) →
            Fourth.Charge (R f) a.τ (Real.exp t^2) M (Real.exp (ε*M)) (Real.exp t^2) := by
  obtain ⟨ξ,A,hξ,hA,ht⟩ := screened_top (Z:=Space Ω) hC
  filter_upwards [h.fourth_joint hξ.le hA hε (2*C),face_large q.beta] with M hm hs
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨_,_,ch⟩ := record_channel ha hf hs
  have hw := ch.small.shrink ch.pos (by linarith only [ch.pos])
  obtain ⟨E,hE,hp',he⟩ := hm rfl ha hf hp hn
  refine ⟨E,hE,hp',?_⟩
  intro z hz G hG R hr f hu hf hsize
  have eq := hr.apply_inverse f
  rw [Local.op_apply] at eq
  have top := ht hw hG (hr.inDomain f) eq (fun x => (W_ceiling hw hξ.le x _).trans hu) hsize
  have hd := screened_size _ hw.pos eq hu (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  exact he z hz top (hu.trans (by nlinarith only [mul_nonneg (sq_nonneg (Real.exp t)) hC]))
    (hd.trans_eq (by ring))


end Critical.Shield.Spatial
