import Critical.TangentQuarticMass
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticWeightedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticWeightedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




variable {G₁ δ : ℝ} {a₁ b₁ : ℕ}

theorem weighted_center {f : UnitTorus → MeshIndex a₁} (hm : Measurable f)
    (hs : 0 < s) (hu : ∀ x, dist x (unitScreeningGridCentre a₁ (f x)) ≤ s)
    (hξ : 0 < ξ) (hr : 0 < r)
    (E : MeshIndex a₁ → Set Z)
    (hme : ∀ i, MeasurableSet (E i)) (hp : ∀ i, μ.real (E i) ≤ δ) (hδ : 0 ≤ δ)
    (c : MeshIndex a₁ → Fin b₁) (hi : ∀ j, iIndepFun (fun i : {i // c i = j} => flag (E i.1)) μ)
    (ht : 0 ≤ T) (hb : T*(4*s)^4 ≤ r^4/2) (u : ℝ) (y : UnitTorus)
    (hy : (∫ x, window (ξ/(6*r)) x y) ≤ G₁*r^4) [IsProbabilityMeasure μ] :
    ∃ B, MeasurableSet B ∧ μ.real B ≤ b₁*Real.exp (-T*u) ∧
      ∀ z ∉ B, (∫ x, flag (E (f x)) z * window (ξ/(6*r)) x y) ≤ (2*δ*G₁+b₁*u)*r^4 := by
  let Y (x : UnitTorus) := window (ξ/(6*r)) x y
  let W (i : MeshIndex a₁) := ∫ x in f ⁻¹' {i}, Y x
  obtain ⟨hl,hh⟩ := mass_limit hm hs hu hξ hr y
  have hw (i : MeshIndex a₁) : T/r^4*W i ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hl i).2 ht).trans (hb.trans_eq (by ring))
  obtain ⟨B,hB,hp',he⟩ := colored_tail E hme hp c hi W (fun i => (hl i).1)
    (by positivity : 0 ≤ T/r^4) hw (u*r^4)
  have hc : Continuous Y := by unfold Y window; fun_prop
  have hY := hc.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
  have hW : ∑ i, W i ≤ G₁*r^4 := hh.trans_le hy
  refine ⟨B,hB,?_,?_⟩
  · rw [show -(T/r^4)*(u*r^4) = -T*u by field_simp; ring] at hp'
    exact hp'
  intro z hz
  rw [(mass_formula hm (fun i => flag (E i) z) hY).2]
  exact (he z hz).trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left hW
    (by positivity : 0 ≤ 2*δ)) le_rfl) (by exact le_of_eq (by ring)))

theorem weighted_everywhere {f : UnitTorus → MeshIndex a₁} (hm : Measurable f)
    (hs : 0 < s) (hu : ∀ x, dist x (unitScreeningGridCentre a₁ (f x)) ≤ s)
    (hξ : 0 < ξ) (hsr : s ≤ r)
    (E : MeshIndex a₁ → Set Z)
    (hme : ∀ i, MeasurableSet (E i)) (hp : ∀ i, μ.real (E i) ≤ δ) (hδ : 0 ≤ δ)
    (c : MeshIndex a₁ → Fin b₁) (hi : ∀ j, iIndepFun (fun i : {i // c i = j} => flag (E i.1)) μ)
    (ht : 0 ≤ T) (hb : T*(4*s)^4 ≤ r^4/2) (u : ℝ)
    (hy : ∀ y, (∫ x, window (ξ/(6*r)) x y) ≤ G₁*r^4) [IsProbabilityMeasure μ] :
    ∃ B, MeasurableSet B ∧ μ.real B ≤ a₁^4*(b₁*Real.exp (-T*u)) ∧ ∀ z ∉ B, ∀ y,
      (∫ x, flag (E (f x)) z * window (ξ/(6*r)) x y) ≤
        Real.exp (ξ/6)*((2*δ*G₁+b₁*u)*r^4) := by
  have hr := hs.trans_le hsr
  choose B hB hP h using fun i => weighted_center hm hs hu hξ hr E hme hp hδ
    c hi ht hb u (unitScreeningGridCentre a₁ i) (hy _)
  refine ⟨⋃ i, B i,MeasurableSet.iUnion hB,?_,?_⟩
  · exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hP i)).trans_eq (by simp [MeshIndex,Fintype.card_fun]))
  intro z hz y
  let y' := unitScreeningGridCentre a₁ (f y)
  let Y (w x : UnitTorus) := window (ξ/(6*r)) x w
  have hI (w : UnitTorus) : Integrable (fun x => flag (E (f x)) z * Y w x) ν := by
    have hc : Continuous (Y w) := by unfold Y window; fun_prop
    exact (mass_formula hm (fun i => flag (E i) z)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h (f y) z (fun he => hz (mem_iUnion.mpr ⟨f y,he⟩))) (Real.exp_pos _).le)
  rw [←integral_const_mul]
  refine integral_mono (hI y) ((hI y').const_mul _) (fun x => ?_)
  dsimp only [Y]
  rw [mul_left_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (flag_nn _ _)
  unfold window
  rw [←Real.exp_add,Real.exp_le_exp]
  have hh : dist x y' ≤ dist x y + r :=
    (dist_triangle x y y').trans (add_le_add le_rfl ((hu y).trans hsr))
  have hg := mul_le_mul_of_nonneg_left hh (show 0 ≤ ξ/(6*r) by positivity)
  rw [mul_add,show ξ/(6*r)*r=ξ/6 by field_simp; ring] at hg
  linarith only [hg]

end Critical.Shield.Spatial.Quartic
