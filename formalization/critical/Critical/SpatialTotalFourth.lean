import Critical.SpatialFourthSmall
import Critical.SpatialTotalKernelCount

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalFourthProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000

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


theorem point_bound (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Flexible.Threshold o q ξ θ) (hs : 0 < θ) (hM : a.i.length = M) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Flexible.Modest o q ξ H θ (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hh : Rare ζ₀ a W₀ j t (o.κ/6) o.γ p.d p.K H) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
      ∀ z ∉ E, ∀ {u}, Top (a.pre j) z u (Real.exp t) ξ A →
        ∀ {τ}, a.τ ≤ τ → τ ≤ Real.exp t^2 → ∃ s, Small s ∧ Real.sqrt τ ≤ s ∧
          s ≤ 8*Real.sqrt τ ∧ ∀ x, W x s o.ξ u ≤ s^2*Flexible.peakFactor o q ξ A H θ M := by
  classical
  obtain ⟨E,hE,hp,he⟩ := hh
  rw [hM] at hp
  refine ⟨E,hE,hp,?_⟩
  intro z hz u top τ hτ hτ'
  obtain ⟨k,hk,h₁,h₂⟩ := final_index (hm.trans hτ) hτ'
    (by linarith only [h.small.unit,h.pos])
  have bound (i : ℕ) (hl : i ≤ k) := hτ.trans (h₁ i hl)
  have im := h.image o u hA (bound k le_rfl)
  have hq := price_nn o q ξ
  refine ⟨width t k,im.small,Real.sqrt_le_sqrt ((h₁ k le_rfl).trans
    (le_mul_of_one_le_left (stage_pos t k).le (by norm_num))),h₂,?_⟩
  refine (regain h top hi hA ht.1 im ?_).1
  have hd := dynamic h o top hi hA ht.1 p.positive p.unit bound
  refine fun x => (hd.bound hs.le hq (mul_nonneg (spill_nn o q ξ) (leak_nn q (ticks a)))
    (initial_nn o q.beta hA ξ) p.far ?_ ht.2 x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (initial_nn o q.beta hA ξ))
  · intro y
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he z hz k y)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi'
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨hb,Flexible.witnessed p (bound (i+1) (Finset.mem_range.mp hb)) ha⟩
  · linarith only [mul_le_mul_of_nonneg_left hk hs.le]




theorem deep_joint (o : Optic (Space Ω) β) (q : Plan β) (H : ℝ) (hξ : 0 ≤ ξ)
    (hA : 0 ≤ A) (hθ : 0 < θ) (D : ℝ) (p : Flexible.Threshold o q ξ θ) :
    ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {t : ℝ} {j : ℕ} {G : KineticMatrix} {hG : matrixCube G (1/8)},
      Channel a W₀ j (Real.exp t) M hG →
      a.i.length = M → Real.exp (-3*M) ≤ a.τ →
      Rare ζ₀ a W₀ j t (o.κ/6) o.γ p.d p.K H →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, Bare a z q.setup.potential → ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ D*L → Real.exp t^2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ D*L →
          Fourth.Charge u a.τ (Real.exp t^2) M (Real.exp (13*θ*M)) L := by
  filter_upwards [Flexible.modest o q ξ H hθ,Flexible.fourth_factored o q ξ H hθ hA q.setup.bound
    (sq_nonneg D),Flexible.blurred_cost o q ξ A H hθ] with M hm hp hc
  intro m a t j G hG h hM hτ hh
  have hm' : Flexible.Modest o q ξ H θ (ticks a) := by rwa [ticks,hM]
  obtain ⟨E,hE,hp',he⟩ := point_bound h p hθ hM hτ hm' hξ hA hh
  refine ⟨E,hE,hp',?_⟩
  intro z hz seed u top L hn ha
  have ht := Flexible.peak_nonneg o q ξ H θ M hA
  constructor
  · obtain ⟨s,hs,_,h₂,hu⟩ := he z hz top le_rfl h.bottom
    have hu' : s^2 ≤ 64*a.τ := by
      refine (pow_le_pow_left₀ hs.pos.le h₂ 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans hτ)]
      norm_num
    refine (h.fourth_bound (o:=o) seed hs hu' top hA ht hu hn ha).mono ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  · intro σ n hσ hn hσ' hₙ hτ' hs'
    obtain ⟨s,hs,h₁,h₂,hu⟩ := he z hz top hτ' hs'
    have h₃ := W_rms hs.pos hs.unit o.hi.le hu
    filter_upwards [h₃.blurred (mul_nonneg (Real.exp_pos _).le ht) hσ hn hσ' h₁ h₂]
      with x hx using hx.trans (hc hn hₙ)

theorem ScarceAt.fourth_joint (h : ScarceAt ζ₀ W₀ φ m L B J K) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ D*L → Real.exp t^2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ D*L →
          Fourth.Charge u a.τ (Real.exp t^2) M (Real.exp (ε*M)) L := by
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  have hθ := (show 0 < ε/13 by positivity)
  obtain ⟨p⟩ := Flexible.threshold o q ξ hθ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  filter_upwards [hs,deep_joint (ζ₀:=ζ₀) (W₀:=W₀) o q H hξ hA hθ D p,face_large q.beta]
    with M hrare hm ht
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := hm h rfl (record_micro ha) (hrare rfl ha hf hp hn)
  rw [show 13*(ε/13) = ε by ring] at he
  exact ⟨E,hE,hp',fun z hz => he z hz (bare_of_origin ha.origin z)⟩

theorem ScarceAt.joint_resolved (h : ScarceAt ζ₀ W₀ φ m L B J K) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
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


end Critical.Shield.Spatial.Deep
