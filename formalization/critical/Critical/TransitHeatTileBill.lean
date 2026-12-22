import Critical.TransitHeatTile
import Critical.TransitHeatLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTileBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat
open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)

private theorem tile_scale {u t D A : ℝ} {d : ℕ} (ht : 0 < t) (hu : 0 < u)
    (ha : 0 < A) (hh : t ≤ A^d*u) (hd : 0 ≤ D) :
    t*((8*(24*(A^2*Real.sqrt t)))^4*D/u^3) ≤ (192:ℝ)^4*A^(8+3*d)*D := by
  have he : Real.sqrt t ^ 4 = t^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht.le]
  rw [mul_pow,mul_pow,mul_pow,he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hh 3)
    (by positivity : 0 ≤ (192:ℝ)^4*A^8*D)
  rw [pow_add,mul_comm 3 d,pow_mul]
  rw [mul_pow] at hp
  linarith only [hp]

namespace Room
variable (h : s.Room w) {i : ℕ} {a D : ℝ} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
    {X : Tangent.Match.Velocity MatrixData} (hj : j < s.grid.k) (hi : i < j)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "p₀" => s.full_trial (lt_of_le_of_lt hi hj)


/-- The price of the fixed window used by the local cascade. Retaining the
probability of the subevent is useful at a rare activated site. -/
theorem measured_rectangle (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe j))
    (hm : AEStronglyMeasurable ((p₀).blockRow h a X (U i)) ((ν₀).restrict (h.safe i))) (hd : 0 ≤ D)
    (he : (p₀).blockNorm h a X (U i) ≤ ENNReal.ofReal D)
    (c c' : UnitTorus) {d : ℕ} (ht : t₀ ≤ A^d*t₁) :
    Cost μ (fun z => (t₀*Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1)))
      (h.faceKernel (hi.trans hj) (direction (reverseVelocity a w.2.1.2.1 X)) U z * Backheat.leg (c'-c)) c (24*(A^2*Real.sqrt t₀))))^2)
      ((192:ℝ)^4*A^(8+3*d)*(D*(μ.real univ)^(63/128:ℝ))) := by
  have hi' : i+1 < s.grid.k := lt_of_le_of_lt hi hj
  have h₀ := s.grid.pos (j+1)
  have h₁ := s.grid.pos (i+1)
  have ha := s.pos
  have hfac := s.first_full hi'
  have hm' : AEStronglyMeasurable ((p₀).blockRow h a X (U i))
      ((ν₀).restrict (h.safe (s.grid.firstFace (s.grid.logPoint (i+1))))) := by rwa [hfac]
  have hμ' : μ ≤ (ν₀).restrict (h.safe (s.grid.firstFace (s.grid.logPoint (i+1)))) := by
    rw [hfac]
    exact hμ.trans (Measure.restrict_mono (h.heat_safe hi.le) le_rfl)
  let R := 24*(A^2*Real.sqrt t₀)
  let T := h.faceKernel (hi.trans hj) (direction (reverseVelocity a w.2.1.2.1 X)) U
  let L z := localEnergy (warm_pos (s.grid.pos (i+1))) (T z * Backheat.leg (c'-c)) c R
  let M := D*(μ.real univ)^(63/128:ℝ)
  have hk : Cost μ L ((8*R)^4*M/t₁^3) := by
    have hcontact : h.contact (p₀).bound (p₀).arc = h.faceContact (hi.trans hj) := by
      have hh : ∀ {l} (hl : l ≤ s.grid.k)
          (hy : s.grid.logPoint (i+1) ∈ s.grid.arc l), l = i →
          h.contact hl hy = h.faceContact (hi.trans hj) := by
        intro l hl hy he'
        subst l
        rfl
      exact hh _ _ hfac
    have he' : (p₀).terminal h (direction (reverseVelocity a w.2.1.2.1 X)) ((p₀).shiftedJet h (direction (reverseVelocity a w.2.1.2.1 X)) (U i)) = T := by
      funext z
      unfold Shot.terminal Shot.shiftedJet T faceKernel Shot.combined
      rw [hcontact,hfac]
    have hu := rectangle_cost (h.faceContact (hi.trans hj))
      (h.measured_face hj hi hw hx hμ hm) (D := M) (fun x => by
        have hv := (p₀).power_event h hw hx hm' hd he hμ' x
        dsimp only at hv
        rw [he',hcontact] at hv
        exact hv) c c' (show 0 < R by unfold R; positivity)
    simpa only [h.face_time (hi.trans hj)] using hu
  have hL : ∀ z, 0 ≤ L z := fun z => local_nonneg _ _ _ _
  change Cost μ (fun z => (t₀*Real.sqrt (L z))^2) _
  have hsq (z) : (t₀*Real.sqrt (L z))^2 = (t₀)^2*L z := by rw [mul_pow,Real.sq_sqrt (hL _)]
  simp_rw [hsq]
  refine ⟨hk.1.const_mul _,?_⟩
  rw [integral_const_mul]
  have hM : 0 ≤ M := by unfold M; positivity
  have hr : 0 < R := by unfold R; positivity
  refine (mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (tile_scale h₀ h₁ ha ht hM) _

theorem tile_bill (hj' : j+1 < s.grid.k) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe j))
    (hm : AEStronglyMeasurable ((p₀).blockRow h a X (U i)) ((ν₀).restrict (h.safe i))) (hd : 0 ≤ D)
    (he : (p₀).blockNorm h a X (U i) ≤ ENNReal.ofReal D)
    (c : UnitTorus × UnitTorus) {d : ℕ} (ht : t₀ ≤ A^d*t₁)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) {Z : (ℕ → Ω) → ℝ}
    (hZ : Cost μ (fun z => Z z^2) N) (hz : ∀ z, 0 ≤ Z z)
    (hb : Cost μ (fun z => ‖h.faceKernel (hi.trans hj)
      (direction (reverseVelocity a w.2.1.2.1 X)) U z‖^2) M)
    (η : ℝ) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, h.tileCost hj' hi z v (Shot.combined h v U z) c η (Z z)^2 ≤ G z) ∧
      Cost μ G (4 * wholePrice v A D M N η (μ.real univ) d) := by
  intro v

  have ha := s.pos
  obtain ⟨G,hg,hg'⟩ := h.fixed_bill hj hi hw hx hμ hm hd he c.2 ht hM hN hZ hb η
  let L z := t₀*Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1)))
    (h.faceKernel (hi.trans hj) v U z * Backheat.leg (c.2-c.1)) c.1 (24*(A^2*Real.sqrt t₀)))
  let F z := h.fixedCost hj hi z v (Shot.combined h v U z) c.2 η (Z z)
  let Y := wholePrice v A D M N η (μ.real univ) d
  have hh : 0 ≤ Y := by unfold Y wholePrice; positivity
  have hl : Cost μ (fun z => L z^2) Y := by
    refine (h.measured_rectangle hj hi hw hx hμ hm hd he c.1 c.2 ht).increase (by positivity) ?_
    unfold Y wholePrice
    have hu : 0 ≤ (192:ℝ)^4*A^(8+3*d)*(D*(μ.real univ)^(63/128:ℝ)) := by positivity
    linarith only [hu,mul_nonneg (norm_nonneg (kinetic v.2.1)) (Real.sqrt_nonneg (μ.real univ)),
      mul_nonneg (Real.exp_pos (-η*A)).le hM,mul_nonneg (Real.exp_pos (-η*A)).le hN]
  refine ⟨fun z => 2^2*(G z + L z^2),?_,?_⟩
  · intro z
    change (F z+L z)^2 ≤ 2^2*(G z+L z^2)
    have hf : 0 ≤ F z := by
      have := hz z
      have := s.grid.pos (j+1)
      unfold F fixedCost
      dsimp only
      positivity
    have h₀ : F z^2 ≤ G z := (pow_le_pow_left₀ hf
      (h.fixed_le_near hj hi z v (Shot.combined h v U z) η (Z z)
        (by rw [dist_self]; exact Real.sqrt_nonneg _)) 2).trans (hg z)
    linarith only [h₀,sq_nonneg (F z-L z),sq_nonneg (F z),sq_nonneg (L z)]
  · have hb' := bill_scale (bill_add hg' hl hh hh) 2
    rw [show (4:ℝ)*wholePrice v A D M N η (μ.real univ) d = 2*(Y+Y) by unfold Y; ring]
    exact hb'

end Room

end Gauge
end Critical.Shield.Method.Vary
