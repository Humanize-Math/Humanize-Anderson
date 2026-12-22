import PaperAlignment.ShapeJumpSchedule
import Critical.TransitArcGreenPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpForkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpForkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpForkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

theorem shapeFactor {σ g : ℝ} (ha : 0 ≤ A) (hσ : 0 < σ) (hg : 0 < g) (X : TangentV) :
    normalization A σ g X = Shot.factor A σ g X := by
  have he : forward σ g X = 0 ↔ X = 0 := by
    rcases X with ⟨x,y,t,U⟩
    simp [forward,div_eq_zero_iff,hσ.ne',hg.ne',Prod.ext_iff]
  simp only [normalization,Shot.factor,he]
  split
  · rfl
  have hx : ‖forward σ g X‖ = max |X.1| ‖(directionAt σ g X).2.1‖ := by
    rw [Prod.norm_def, Prod.norm_def (forward σ g X).2]
    change max ‖-X.1‖ (max ‖(directionAt σ g X).2.1‖ ‖(0:State)‖) = _
    rw [norm_zero,max_eq_left (norm_nonneg _),norm_neg,Real.norm_eq_abs]
  rw [hx]
  have hp := Real.exp_pos (8*A)
  refine le_antisymm (max_le_max le_rfl (div_le_div_of_nonneg_right (le_max_right _ _) hp.le))
    (max_le (le_max_left _ _) ?_)
  rw [div_le_iff₀ hp]
  exact max_le ((le_mul_of_one_le_right (abs_nonneg X.1) (Real.one_le_exp_iff.mpr
    (by positivity))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le))
    ((div_le_iff₀ hp).mp (le_max_right _ _))

include d in
theorem shapeFactor_eq (X : TangentV) :
    normalization A (r₀) w.2.1.2.1 X = Shot.factor A (r₀) w.2.1.2.1 X := by
  have hg := (h₀).data.g_positive
  have he : (h₀).data.g = w.2.1.2.1 := (values (h₀).pos w.2.1 (h₀).inside).2.1
  exact shapeFactor (F₀.pinned rₛ).pos.le (d.fit.pos (Nat.zero_le _)) (hg.trans_eq he) X

def shapeSampleRow (hk : k ≤ endIndex) (X : TangentV) (e : Marker N A θ k)
    (t : UnitTorus) :=
  d.good.indicator (fun z =>
    Shot.trim A (ShapeGauges.feedback d (e.1.1.isLt.trans_le hk) X (place e t) z /
      Shot.factor A (r₀) w.2.1.2.1 X))

theorem shapeOffsetMixed (hk : k ≤ endIndex) (X : TangentV)
    (S : Finset (Marker N A θ k × Marker N A θ k)) (hs : S ⊆ (d.pairs hk).active)
    (L : UnitTorus → Marker N A θ k × Marker N A θ k → ℝ)
    (hL : ∀ i, Measurable (fun t => L t i))
    {δ : ℝ} (hK : 2 ≤ K) (he : 0 < ε) (ha : 0 ≤ a₁) (hb : Real.exp (10*A) ≤ a₂) (hr : 0 ≤ r₁+δ)
    (hc : ∀ t, totalWeight (d.pairs hk) S (L t) ≤ c)
    (hsmall : ∀ t, ∀ i ∈ S, L t i ≠ 0 → (d.pairs hk).radius i.1 ≤ ρ →
      Bound ν₀ 128 ((motionRows d X k i.1.1.1).read (place i.1 t)) a₁)
    (hv : ∀ t, ∀ i ∈ S, L t i ≠ 0 → ρ < (d.pairs hk).radius i.1 →
      Allowance W ρ 128 (fun z => ShapeGauges.feedback d (i.1.1.1.isLt.trans_le hk) X (place i.1 t) z /
          Shot.factor A (r₀) w.2.1.2.1 X) a₁ a₂ r₁ δ) :
    let b := shapeMotion d hk X
    Allowance W ρ 128 (fun z => ∫ t, ∑ i ∈ S, L t i * ‖b.perturb.term t i z‖
      ∂(b.offset : Measure UnitTorus)) (c*pairFee K a₁) (c*pairFee K a₂)
        (c*pairLoss A K (r₁+δ)) ε := by
  intro b
  let G := scan (motionRows d X k) N θ k
  refine gated_cells ((h₀).channels (endLevel)) G (d.pairs hk) S hs L hL
    (b.offset : Measure UnitTorus) hK he ha ((Real.exp_pos _).le.trans hb) hr hc ?_
  intro t i hi h'
  rcases le_or_gt ((d.pairs hk).radius i.1) ρ with hl|hl
  · have hm : Measurable (G.G i.1 t) := (G.measured i.1).comp measurable_prodMk_left
    have hu : Bound ν₀ 256 (G.G i.1 t) a₂ :=
      (Bound.constant (μ:=ν₀) (p:=256) (x:=Real.exp (10*A))
        (by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])).major hm.aestronglyMeasurable
        (.of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact G.bound i.1 t z)
    exact small_cell _ G (d.pairs hk) i.1 t hl (hsmall t i hi h' hl) hu hr
  refine recurrent_cell _ G (d.pairs hk) i.1 t ((hv t i hi h' hl).major ?_)
  have hq : G.G i.1 t =ᵐ[ν₀] d.shapeSampleRow hk X i.1 t := by
    -- Use the row at the time of its insertion.
    have hh := motionRows_eq d hk X i.1.1.1.isLt
    have hu := hh.mono (fun _ hz => hz (place i.1 t))
    simp only [d.shapeFactor_eq X] at hu
    exact hu
  filter_upwards [hq] with z hz
  rw [hz,shapeSampleRow]
  by_cases hg : z ∈ d.good
  · rw [indicator_of_mem hg,Real.norm_eq_abs, Real.norm_eq_abs]
    exact Shot.trim_self _ _
  rw [indicator_of_not_mem hg,norm_zero]
  exact norm_nonneg _

theorem shapeOffsetBill (hk : k ≤ endIndex) (X : TangentV)
    (S : Finset (Marker N A θ k × Marker N A θ k)) (hs : S ⊆ (d.pairs hk).active)
    (L : UnitTorus → Marker N A θ k × Marker N A θ k → ℝ)
    (hL : ∀ i, Measurable (fun t => L t i))
    (x : UnitTorus) {δ : ℝ} (D : ℕ) (H : ℝ) (hA : Price A D H)
    (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hcal : ∀ i < k, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (ha : 0 ≤ a₁) (hb : Real.exp (10*A) ≤ a₂) (hr : 0 ≤ r₁+δ)
    (hl : ∀ t, ∀ i ∈ S, ‖L t i‖ ≤ 1) (hnear : ∀ t, ∀ i ∈ S, L t i ≠ 0 →
      dist x (place i.1 t) < A^D/lattice N A θ k i.1.1.1)
    (hsmall : ∀ t, ∀ i ∈ S, L t i ≠ 0 → (d.pairs hk).radius i.1 ≤ ρ →
      Bound ν₀ 128 ((motionRows d X k i.1.1.1).read (place i.1 t)) a₁)
    (hv : ∀ t, ∀ i ∈ S, L t i ≠ 0 → ρ < (d.pairs hk).radius i.1 →
      Allowance W ρ 128 (fun z => ShapeGauges.feedback d (i.1.1.1.isLt.trans_le hk) X (place i.1 t) z /
          Shot.factor A (r₀) w.2.1.2.1 X) a₁ a₂ r₁ δ) :
    let b := shapeMotion d hk X
    Allowance W ρ 128 (fun z => ∫ t, ∑ i ∈ S, L t i * ‖b.perturb.term t i z‖
      ∂(b.offset : Measure UnitTorus)) (A^(4*D+15)*a₁) (A^(4*D+15)*a₂)
        (A^(4*D+15)*(r₁+δ) + Real.exp (-H*A)) (Real.exp (-H*A)) := by
  intro b
  have hp := (F₀.pinned rₛ).pos
  have h₄ : 4 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hc t := (d.window_weight hk hw hcal (pow_pos hp D) x t S hs (L t) (hl t)
    (hnear t)).trans (d.window_polynomial hn D)
  refine (d.shapeOffsetMixed hk X S hs L hL (K:=A^2) (by nlinarith only [h₄])
    (Real.exp_pos (-H*A)) ha hb hr hc hsmall hv).mono ?_ ?_ (hA hr) le_rfl
  · exact pair_price h₄ ha (4*D+11)
  exact pair_price h₄ ((Real.exp_pos _).le.trans hb) (4*D+11)

variable {lo D : ℕ}
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
local notation "loss" => Real.exp (-H*A)
local notation "tariff" => amount A θ D j

/-- Only the earlier cells whose physical radius exceeds the target
ball need an inductive bound. -/
theorem shapeListPrice (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (hk : k ≤ j+1) {Z : (ℕ → Ω) → ℝ}
    (b : d.shapeWindowList (hk.trans h.last) X lo D Z)
    (hist : ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) ((tariff) k) (d.shapeNormalizedRow hi X t)) :
    Bill W (R₀) a₁ a₂ (loss) (A^(4*D+16)*(tariff) k) Z := by
  have ha : 4 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hb : 0 ≤ a₂ := (Real.exp_pos _).le.trans h.two
  have hu : 1 ≤ (tariff) k := one_le_pow₀ (one_le_pow₀ (by linarith))
  have hv := zero_lt_one.trans_le hu
  have h₁ := h.one
  have hn := (Nat.cast_le.mpr hk).trans h.length
  have he := b.value
  dsimp only at he
  rw [he]
  refine Bill.motion ha h.one hb (Real.exp_pos _).le hu ?_
  refine d.shapeOffsetBill (hk.trans h.last) X b.S b.hs b.L b.measured b.x D H h.price
    h.plate hn (fun i hi => h.calibrated i (hi.trans_le hk))
    (mul_nonneg hv.le h.one) (h.two.trans (le_mul_of_one_le_left hb hu))
    (add_nonneg (mul_nonneg hv.le (Real.exp_pos _).le) (mul_nonneg hv.le (Real.exp_pos _).le))
    b.size b.near ?_ ?_
  · intro t i hi _ _
    have hi' := i.1.1.1.isLt.trans_le hk
    have hh := h.rows i.1.1.1 (b.after _ hi) (Nat.le_of_lt_succ hi') (place i.1 t)
    rw [scan_kept d X hi'] at hh
    rw [scan_kept d X i.1.1.1.isLt]
    exact hh.mono (le_mul_of_one_le_left h₁ hu)
  intro t i _ _ hl
  have hh := d.late_depth h.last h.slot hk i.1 hl
  exact hist i.1.1.1 (by omega) i.1.1.1.isLt _ _

theorem shapeNextPrice (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (hk : k ≤ j+1) {Z : (ℕ → Ω) → ℝ}
    (b : d.shapeNextCost (hk.trans h.last) X l lo D a₁ a₂ H Z)
    (hist : ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) ((tariff) k) (d.shapeNormalizedRow hi X t)) :
    Bill W (R₀) a₁ a₂ (loss) (A^(5*D+17)*(tariff) k) Z := by
  obtain ⟨U,T,hU,⟨b⟩,hz⟩ := b
  have hp := (F₀.pinned rₛ).pos
  have ha : 1 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hb := (Real.exp_pos _).le.trans h.two
  have hr := (Real.exp_pos (-H*A)).le
  have hm := (d.shapeListPrice h hk b hist).scale (pow_nonneg hp.le D)
  have hc : 1 ≤ A^D*(A^(4*D+16)*(tariff) k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ha) (one_le_pow₀ (one_le_pow₀ ha)))
  refine ((hU.mono h.one hb hr hc).combine hm ?_).mono h.one hb hr ?_
  · filter_upwards [hz] with z hq
    simpa only [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.le D) (norm_nonneg _))] using hq
  rw [← mul_assoc (A^D),← pow_add,← mul_assoc,
    show 5*D+17 = D+(4*D+16)+1 by omega,pow_succ A (D+(4*D+16))]
  exact mul_le_mul_of_nonneg_right ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [(F₀.pinned rₛ).large]) (by positivity)))
    (zero_le_one.trans (one_le_pow₀ (one_le_pow₀ ha)))

theorem shapeRecurrentPrice (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (b : d.shapeRestarts j l lo D H a₁ a₂ X) {k : ℕ} (hk : k ≤ j+1) :
    ∀ i, j-depth θ ≤ i → i < k → ∀ hi : i < endIndex, ∀ t,
      Bill W (R₀) a₁ a₂ (loss) ((tariff) k) (d.shapeNormalizedRow hi X t) := by
  induction k with
  | zero => intro i _ hi; omega
  | succ k ih =>
    have hp : 1 ≤ A := by linarith only [(F₀.pinned rₛ).large]
    have hb := (Real.exp_pos _).le.trans h.two
    have hr := (Real.exp_pos (-H*A)).le
    have hu := ih (Nat.le_of_succ_le hk)
    intro i hi h' hi' t
    rcases (Nat.le_of_lt_succ h').eq_or_lt with he|hl
    · subst i
      have hh := d.shapeNextPrice h (Nat.le_of_succ_le hk) (b k hi (by omega) hi' t) hu
      rw [show (tariff) (k+1) = A^(5*D+17)*(tariff) k by
        unfold amount
        rw [show k+1-(j-depth θ) = k-(j-depth θ)+1 by omega,pow_succ']]
      exact hh
    exact (hu i hi hl hi' t).mono h.one hb hr
      (pow_le_pow_right₀ (one_le_pow₀ hp) (Nat.sub_le_sub_right (Nat.le_succ k) _))

theorem shapeTerminalPrice (h : d.shapeRegister J j l lo D H a₁ a₂ X)
    (b : d.shapeRestarts j l lo D H a₁ a₂ X)
    {Z : (ℕ → Ω) → ℝ} (hz : d.shapeNextCost h.last X l lo D a₁ a₂ H Z) :
    Bill W (R₀) a₁ a₂ (loss) (A^(overhead θ D)) Z := by
  have hh := d.shapeNextPrice h (le_refl _) hz (d.shapeRecurrentPrice h b le_rfl)
  have hp : 1 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  refine hh.mono h.one ((Real.exp_pos _).le.trans h.two) (Real.exp_pos _).le ?_
  unfold amount overhead
  rw [←pow_succ',pow_mul]
  exact pow_le_pow_right₀ (one_le_pow₀ hp) (by omega)


variable {e : ℕ} {S : Set (ℕ → Ω)}
theorem shapePaidEntry (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D v)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    {Y Z : (ℕ → Ω) → ℝ}
    (hz : d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ (σ₀)*‖Z z‖) :
    PiecesAt (F₀.pinned rₛ) l (overhead θ D + e) v (L+14) H Y := by
  have hp := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  exact (d.shapeTerminalPrice h b hz).paid hp (F₀.pinned rₛ).pos.le ha (hm hh hp hs) hy

theorem shapePaidCut (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D v)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    {Y Z : (ℕ → Ω) → ℝ} (hS : MeasurableSet S)
    (hz : d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂(ν₀).restrict S, z ∉ E → ‖Y z‖ ≤ (σ₀)*‖Z z‖) :
    PiecesAt (F₀.pinned rₛ) l (overhead θ D + e) v (L+14) H ((S \ E).indicator Y) := by
  apply d.shapePaidEntry h b hm hh hs ha hz
  filter_upwards [(ae_restrict_iff' hS).mp hy] with z h'
  by_cases hi : z ∈ S \ E
  · rw [Set.indicator_of_mem hi]
    exact h' hi.1 hi.2
  rw [Set.indicator_of_not_mem hi,norm_zero]
  exact mul_nonneg (Shot.factor_pos A (r₀) w.2.1.2.1 X).le (norm_nonneg _)

theorem shapeGreenPaidEntry (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D 1)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    (hS : MeasurableSet S) (hE : MeasurableSet E)
    (ht : (ν₀).real E ≤ Real.exp (-256*((c+1)*A)))
    (hp : (A^(36+1))⁻¹*H + (Real.exp (c*A)*H)*Real.exp (-((c+1)*A)) ≤ (A^36)⁻¹*H)
    {Y : (ℕ → Ω) → ℂ} (hY : Bound ((ν₀).restrict S) 256 Y (Real.exp (c*A)*H))
    {Z : (ℕ → Ω) → ℝ}
    (hz : d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂(ν₀).restrict S, z ∉ E → ‖Y z‖ ≤ (σ₀)*‖Z z‖) :
    GreenPieces W ((ν₀).restrict S) (sensorRadius (F₀.pinned rₛ) l) Y (A^(overhead θ D + e)*H)
      (Real.exp ((L+14)*A)*H) ((A^36)⁻¹*H) := by
  refine GreenPieces.recover hS hE ht hY (d.shapePaidCut h b hm hh hs ha hS hz ?_) hp
  filter_upwards [hy] with z h'
  rw [norm_norm]
  exact h'


end Board
end Gauge
end Critical.Shield.Method.Vary
end
