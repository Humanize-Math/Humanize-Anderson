import PaperAlignment.PowerMarkedCharges
import Critical.AnnulusFreeCrudeGood

/-! Off-diagonal decay and spatial tails with both actual inverse legs. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance markedJumpSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedJumpBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

/-- Spatial estimate at a single observation radius, uniform in the direction.
The index of the last noise coordinate may come from either grid. -/
def LocalMarked (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (x : UnitTorus) (u : Directions n),
    (∀ i, Supported (u i) (closedBall x (2*r))) →
      ‖markedJump a z (h.jointRate (coord n) k z u) p‖ ≤
        G * (Real.exp (-κ*(dist x p.1/r)) * ‖u‖)

open Spatial.Fourth
open private local_price from Critical.AnnulusFreeCrudeJump
open private local_scale_eighth from Critical.AnnulusFreeCrudeColumns

/-- At the center use the unrestricted derivative. For remote inputs
the projection fixes every direction supported on its own ball. -/
theorem local_marked (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y →
        h.MarkedCharges (coord n) k z a
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.LocalMarked n k z a κ r (Real.exp (4*κ)*Y) := by
  filter_upwards [h.marked_charges (coord n) hk] with z hz
  intro hs a κ r Y hκ hr ha hY hc p x u hu
  obtain ⟨hall,hfar⟩ := hz hs a
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [marked_jump_norm]
  have hp := a.positive
  by_cases hx : 4*r < dist x p.1
  · have hs' := hfar x p.1 hx u p (by rw [dist_self]; positivity)
    dsimp only at hs'
    rw [beams_fix hu] at hs'
    have hw : Real.exp (-κ*(dist p.1 p.2/r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hκ.le) (div_nonneg dist_nonneg hr.le))
    refine (mul_le_mul_of_nonneg_left (hs'.trans (mul_le_of_le_one_right
      (by positivity) hw)) (by positivity : 0 ≤ a.S^3)).trans ?_
    rw [←mul_assoc,←mul_assoc,he]
    calc
      _ = 1*Y * (Real.exp (-κ*(dist x p.1/r))*‖u‖) := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp_iff.mpr (by positivity)
  have hw : Real.exp (-(2*κ)*(dist p.1 p.2/r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (div_nonneg dist_nonneg hr.le))
  refine (mul_le_mul_of_nonneg_left ((hall u p).trans (mul_le_of_le_one_right
    (by positivity) hw)) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [←mul_assoc,he]
  refine (le_mul_of_one_le_left (mul_nonneg hY (norm_nonneg u))
    (local_price hκ.le hr (le_of_not_gt hx))).trans_eq ?_
  ring

variable {h}

theorem LocalMarked.parts (hh : h.LocalMarked n k z a κ r G) (p : Atom)
    {ι : Type*} (I : Finset ι) (x : ι → UnitTorus) (U : ι → Directions n)
    (u : Directions n) (hu : ∑ j ∈ I, U j = u)
    (hs : ∀ j ∈ I, ∀ i, Supported (U j i) (closedBall (x j) (2*r))) :
    ‖markedJump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * ∑ j ∈ I, Real.exp (-κ*(dist (x j) p.1/r)) * ‖U j‖ := by
  have he : markedJump a z (h.jointRate (coord n) k z u) p =
      ∑ j ∈ I, markedJump a z (h.jointRate (coord n) k z (U j)) p := by
    rw [←hu]
    simp only [markedJump,markedDensity,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hh p (x j) (U j) (hs j hj))

theorem LocalMarked.mono (hz : h.LocalMarked n k z a κ r G) (hg : G ≤ Y) :
    h.LocalMarked n k z a κ r Y := by
  intro p x u hu
  exact (hz p x u hu).trans (mul_le_mul_of_nonneg_right hg (by positivity))
/-- Only the single-sample column data at the observation scale are needed.
In particular there is no condition on later perturbations. -/
def MarkedColumns (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r C G : ℝ) : Prop :=
  (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
    ThinPrefix s.grid (fun l => h.frozenMask l z) k (d+2) C) ∧
  h.EnergyBound (coord n) k (w.2.1.2.1*G) z ∧
  h.beamLedger n k z (κ/8) r (w.2.1.2.1*G) (4*r) ∧
  ∀ x, ScaledEighth (markedColumn a z x)
    x (4*κ) r G

variable {C : ℝ}

theorem MarkedColumns.charges [NeZero n] (hz : h.MarkedColumns n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hp : columnAllowance q.setup (by positivity : 0 < κ/8) C G G ≤ G^3) :
    Nonempty (h.MarkedCharges (coord n) k z a
      (κ/8) r (w.2.1.2.1*G^3/r^6) (fun x u => beams n x (2*r) u) (4*r)) := by
  obtain ⟨⟨d,hd,hd',ht⟩,hE,hL,hcol⟩ := hz
  have hk' : 0 < κ/8 := by positivity
  have h₁ := h.package_ready hj hk' hr hε (mul_nonneg hg hG) hE hL
  have h₂ := dimension_fee q.setup hk' hr hu ha hG hg hC (pow_nonneg hG 3) hp
  have h₃ := h.heated_marked (coord n) hj hr hu hd hd' hC hs ht hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hG))
    (fun x => (local_scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat hj hr hs (by positivity)) h₁ h₂
  rw [show 4*r/2 = 2*r by ring] at h₃
  exact h₃

def GlobalMarked (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (u : Directions n),
    ‖markedJump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * ‖u‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))


theorem global_marked (h : s.Room w) (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y T : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y → Y ≤ T →
        h.MarkedCharges (coord n) k z a
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.GlobalMarked n k z a κ r T := by
  filter_upwards [h.marked_charges (coord n) hk] with z hz
  intro hs a κ r Y T hκ hr ha hY hT hc p u
  obtain ⟨hall,_⟩ := hz hs a
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [marked_jump_norm]
  have hp := a.positive
  refine (mul_le_mul_of_nonneg_left (hall u p) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [← mul_assoc,← mul_assoc,he]
  gcongr


theorem LocalMarked.exterior (hh : h.LocalMarked n k z a κ r G) (hr : 0 < r)
    (hu : r ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G)
    (p : Atom) (M : ℝ) (u : Directions n) (hs : ∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) :
    ‖markedJump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * (packing (κ/2) * (Real.exp (κ/2) * Real.exp (-(κ/2)*M) * ‖u‖)) := by
  obtain ⟨b⟩ := Seed.cover hr
  have hb (j : Fin b.n) (_ : j ∈ Finset.univ) (i : Fin n) :
      Supported (crudeCell b j u i) (closedBall (b.center j) (2*r)) := by
    filter_upwards [crudeCell_supported b j u i] with y hy hn
    exact hy fun hy' => hn (Metric.closedBall_subset_closedBall (by linarith only [hr]) hy')
  refine (hh.parts p Finset.univ b.center (fun j => crudeCell b j u) u
    (crudeCell_sum b u) hb).trans (mul_le_mul_of_nonneg_left ?_ hg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (crudeCell_weight b hr hu (half_pos hk) p.1)
    (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hn : dist (b.center j) p.1 < M*r-r
  · have hz : crudeCell b j u = 0 := by
      apply crudeCell_zero
      intro i
      filter_upwards [hs i] with y hy hmem
      apply hy
      intro hy'
      apply hy'
      exact mem_ball.mpr ((dist_triangle y (b.center j) p.1).trans_lt
        (by linarith only [hn,mem_closedBall.mp hmem]))
    rw [hz,norm_zero,mul_zero]
    positivity
  have hdist : M-1 ≤ dist (b.center j) p.1/r :=
    (le_div_iff₀ hr).mpr (by linarith only [le_of_not_gt hn])
  rw [← Real.exp_add,← mul_assoc,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hdist hk.le]))
    (crudeCell_norm b j u) (norm_nonneg _) (Real.exp_pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary

