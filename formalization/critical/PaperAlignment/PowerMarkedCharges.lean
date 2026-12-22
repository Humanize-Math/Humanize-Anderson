import PaperAlignment.PowerMarkedWeight
import Critical.AnnulusFreeGradientHeated

/-! Derivative estimates applied to the two physical K⁻¹-smoothed legs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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
local instance markedChargeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedChargeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}

variable (π : ℕ → H →L[ℝ] RealTorusL2)

open Spatial.Fourth
local notation "V" => UnitTorusL2
local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ} {a : Contact (ℕ → Ω) β} {t : ℝ} {ht : 0 < t} {κ r C : ℝ} {F : ℕ → ℝ}
open Shot

def markedDensity (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :=
  (((a.base^2)⁻¹:ℝ):ℂ) * ⟪markedColumn a z p.1,T (markedColumn a z p.2)⟫_ℂ

theorem markedDensity_norm (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    ‖markedDensity a z T p‖ =
      (a.base^2)⁻¹ * ‖⟪T (markedColumn a z p.2),markedColumn a z p.1⟫_ℂ‖ := by
  rw [markedDensity,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← inner_conj_symm,Complex.norm_conj]

def markedJump (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :=
  -((a.S^3:ℝ):ℂ) * markedDensity a z T p

theorem marked_jump_norm (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    ‖markedJump a z T p‖ = a.S^3 * ‖markedDensity a z T p‖ := by
  rw [markedJump,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by have := a.positive; positivity)]

theorem marked_jump_eq (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    markedJump a z T p = -((a.S^3:ℝ):ℂ) *
      ⟪a.G z (markedSource a p.1),T (a.G z (markedSource a p.2))⟫_ℂ := by
  rw [markedJump,markedDensity,markedColumn,markedColumn,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  have hb := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  push_cast
  field_simp
  ring

structure MarkedPrices (h : s.Room w) (a : Contact (ℕ → Ω) β) (k : ℕ)
    (z : ℕ → Ω) (κ r C : ℝ) (F : ℕ → ℝ) : Prop where
  plain : ∀ x, Cost (weightedColumn (4*κ) r x (markedColumn a z x)) C
  early : ∀ i < k, ∀ x,
    ActiveCost (h.activeZone i z) (gradientHeat s i (markedColumn a z x)) x (4*κ) r (F i)

theorem marked_kernel (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k → ∀ d : H, ∀ (a : Contact (ℕ → Ω) β)
      {κ r C : ℝ} {F : ℕ → ℝ}, 0 ≤ κ → 0 < r → h.MarkedPrices a k z κ r C F →
      ∀ p : PT,
      ‖markedDensity a z (h.jointRate π k z d) p‖ ≤
        (a.base^2)⁻¹ * h.weighted_fee π k z d (4*κ) r p.2 C F *
          Real.exp (-(8*κ)*(dist p.1 p.2/r)) := by
  filter_upwards [h.weighted_noise π hk] with z hz
  intro he d a κ r C F hκ hr hcol p
  rw [← h.frozenSafe_eq hk] at he
  rw [markedDensity_norm,← h.frozenNoise_eq π k z,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw := hz (h.frozenSafe_good he) d (by positivity : 0 ≤ 4*κ) hr
    (hcol.plain p.2) (hcol.plain p.1) (fun i hi => hcol.early i hi p.2)
    (fun i hi => hcol.early i hi p.1)
  rw [show 2*(4*κ) = 8*κ by ring,dist_comm p.2 p.1] at hw
  exact hw
/-- Spatial fourth moments of the two solution columns and weighted L² costs
of the actual amplitudes written at earlier layers. -/
structure MarkedCharges (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r P : ℝ) (Q : UnitTorus → H → H) (L : ℝ) where
  C : ℝ
  F : ℕ → ℝ
  columns : h.MarkedPrices a k z κ r C F
  total : ∀ d : H, (a.base^2)⁻¹ * (|w.2.1.2.1| * ‖π 0 d‖ * Real.sqrt C +
    ∑ i ∈ Finset.range k, (fee) i * Spatial.Gate.energy (h.incidence π i z d) *
      Real.sqrt (F i)) ≤ P * ‖d‖
  far : ∀ c e : UnitTorus, L < dist c e → ∀ d : H,
    (a.base^2)⁻¹ * h.weighted_fee π k z (Q c d) (-(4*κ)) r c C F ≤
      P * ‖d‖ * Real.exp (2*κ*(dist c e/r))

theorem marked_charges (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β)
      {κ r P L : ℝ} {Q : UnitTorus → H → H},
      0 ≤ κ → 0 < r → 0 ≤ P → 2*r ≤ L → h.MarkedCharges π k z a κ r P Q L →
      let f := fun d p => markedDensity a z (h.jointRate π k z d) p
      (∀ d : H, ∀ p : PT, ‖f d p‖ ≤ P * ‖d‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))) ∧
        ∀ c e : UnitTorus, L < dist c e → ∀ d : H, ∀ p : PT, dist p.1 e ≤ r/2 →
          ‖f (Q c d) p‖ ≤ P * ‖d‖ * Real.exp (-κ*(dist c e/r)) *
            Real.exp (-κ*(dist p.1 p.2/r)) := by
  filter_upwards [h.marked_kernel π hk] with z hz
  intro hs a κ r P L Q hκ hr hp hl hq f
  constructor
  · intro d p
    refine (hz hs d a hκ hr hq.columns p).trans ?_
    exact h.fee_direct_decay π d hq.C hq.F hκ hr (by positivity) (by positivity)
      p.1 p.2 (hq.total d)
  intro c e he d p he'
  have hb : 2 ≤ dist c e/r := (le_div_iff₀ hr).mpr (hl.trans he.le)
  refine (hz hs (Q c d) a hκ hr hq.columns p).trans ?_
  exact h.fee_remote_decay π (Q c d) hq.C hq.F hκ hr (by positivity) (by positivity)
    hb he' (hq.far c e he d)

open Tangent.FreeSum Shot
variable {b U T : ℝ}
theorem charged_marked (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hk : 0 < κ) (hcol : ∀ x, HeatedColumn s k (markedColumn a z x) x (4*κ) r U T) :
    h.MarkedPrices a k z κ r U (sparsePrice s k (by positivity : 0 < 4*κ) r b C T) := by
  refine ⟨fun x => (hcol x).plain,fun i hi x => ?_⟩
  exact ((h.charged_column hj hr hu hb hc ha ha (by positivity) (hcol x)).previous i hi).mono
    Set.subset_union_left

variable {Q : UnitTorus → H → H} {L D G P₀ : ℝ}

theorem heated_marked (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hk : 0 < κ) (hG : 0 ≤ G)
    (hcol : ∀ x, HeatedColumn s k (markedColumn a z x) x (4*κ) r U T)
    (hd : h.PerturbationBounds π k z κ r D G Q L)
    (hP : (a.base^2)⁻¹ * packageCost q.setup (by positivity : 0 < 4*κ) r C T U D G ≤ P₀) :
    Nonempty (h.MarkedCharges π k z a κ r P₀ Q L) := by
  have hk' : 0 < 4*κ := by positivity
  refine ⟨⟨U,sparsePrice s k hk' r b C T,
    h.charged_marked hj hr hu hb hc ha hk hcol,?_,?_⟩⟩
  · intro d
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (norm_nonneg d))
    rw [mul_assoc (a.base^2)⁻¹]
    exact mul_le_mul_of_nonneg_left (package_fee hj hr hb hb' hc ht' hk' hG
      (norm_nonneg d) _ (hd.plain d) (hd.layers d)) (by positivity)
  intro c e he d
  let Z := ‖d‖ * Real.exp (2*κ*(dist c e/r))
  have hZ : 0 ≤ Z := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨h₀,h₁⟩ := hd.remote c e he d
  rw [mul_assoc P₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP hZ)
  rw [mul_assoc (a.base^2)⁻¹]
  exact mul_le_mul_of_nonneg_left (package_fee hj hr hb hb' hc ht' hk' hG hZ _
    h₀ h₁) (by positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
