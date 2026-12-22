import Critical.OriginSlide

/-! A uniform bound on the secants of the sixth-order correction
for the full cubic field on the torus. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

def Prices (φ : UnitTorusMollifier) (ε t : ℝ) : Prop :=
  0 < ε ∧ 2 < ε⁻¹ ∧ 4*φ.radius < ε⁻¹ ∧
  ∃ M : ℝ, 15*(2+M)*M^2 ≤ t ∧ ∀ {i j : Cutoff} {h : ℝ},
    h ∈ Set.Icc (-1:ℝ) 1 → i.ε = ε * Real.exp (-h) → j.ε = ε →
      ∃ u, Wick.Envelope φ i j h M u ∧ (∑' k,u k) ≤ (ε⁻¹)^4*M

theorem prices (φ : UnitTorusMollifier) :
    ∀ᶠ N in atTop, ∀ {L : ℝ}, N ≤ L → Prices φ (Real.exp (-L)) (root N) := by
  obtain ⟨M,_,hm⟩ := Wick.envelope_exists φ
  obtain ⟨K,hK⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_gt_atTop (2:ℝ),eventually_gt_atTop (4*φ.radius),
    eventually_ge_atTop K,grows.eventually (eventually_ge_atTop (15*(2+M)*M^2))]
    with N hn hx hk ht
  intro L hL
  have he : N ≤ (Real.exp (-L))⁻¹ := by
    rw [Real.exp_neg,inv_inv]
    linarith only [hL,Real.add_one_le_exp L]
  refine ⟨Real.exp_pos _,hn.trans_le he,hx.trans_le he,M,ht,?_⟩
  intro i j h hh hi hj
  exact hK _ (hk.trans he) hh (by simpa only [inv_inv] using hi)
    (by simpa only [inv_inv] using hj)

theorem full_control (hp : Prices φ ε t) (hQ : matrixCube Q (1/8))
    (ht : 0 < (ε*ℓ)^2) (hu : (ε*ℓ)^2 ≤ 1) (hs : Small t g ℓ) (hC : C+2 ≤ t)
    (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2)
    (ha : |a| ≤ 2*C*(g*ℓ^2)^2) (hw : |w| ≤ g^2) :
    let V := varianceSample W φ hQ ε ℓ c g a w
    let B := varianceCurve φ Q ε ℓ c g a w
    ∀ᶠ h in 𝓝[≠] (0:ℝ), Step h (V h-B h) (V 0-B 0) (t^2*(g*ℓ^2)^5/2) := by
  intro V B
  obtain ⟨he,h₁,h₂,M,hM,hm⟩ := hp
  have hz := sample_limits W h₁ h₂ ht hu hQ hs.positive c a w
  obtain ⟨j,hj,hv⟩ := hz.self_of_nhds.2
  rw [neg_zero,Real.exp_zero,mul_one] at hj
  have hr : ∀ᶠ h in 𝓝 (0:ℝ), h ∈ Set.Icc (-1:ℝ) 1 :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with h hh h' hn
  obtain ⟨i,hi,hu'⟩ := hh.2
  obtain ⟨u,hp',hu''⟩ := hm h' hi hj
  have he' := tail_control (a := a) (w := w) (c := c) W hp' hn (abs_le.mpr h') (inv_pos.mpr he) hM hu'' hQ hs hC
  rw [inv_inv] at he'
  have hx := he' hc ha hw
  exact ⟨le_of_tendsto' hu'.abs (fun s => (hx s).left),
    le_of_tendsto' hv.abs (fun s => (hx s).right),
    le_of_tendsto' (hu'.sub hv).abs (fun s => (hx s).change)⟩

end Critical.Tangent.Origin
