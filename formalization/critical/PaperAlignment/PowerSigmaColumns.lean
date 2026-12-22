import PaperAlignment.PowerSigmaShell
import PaperAlignment.PowerMarkedColumns
import PaperAlignment.PowerMarkedDrift

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedWeightFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol
variable {k : ℕ} (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus)

def markedColumnRatio := (a.base:ℂ) • a.G z (ratioSource a x)

theorem marked_sixteenRatio {r D Z:ℝ} (hr : 0 < r) (he : a.S = r^2) (hu : r ≤ 1)
    (hd : D ≤ Z^8) (ha : PowerArc16 a z D (ratioConst+1)) :
    ScaledSixteenth (markedColumnRatio a z x) x 0 r Z := by
  have hs := a.positive
  have hb := a.base_pos
  let f := ratioSource a x
  have hh : a.S ≤ 1 := he.le.trans (pow_le_one₀ hr.le hu)
  have hc : ‖(a.S:ℂ) • (a.base:ℂ) • f‖ ≤ ratioConst+1 := by
    have h₀ : ‖((a.S^2:ℝ):ℂ) • f‖ ≤ ratioConst := ratio_particle_bound a hh x
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),sq,mul_assoc] at h₀
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hb.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (marked_base a) (norm_nonneg _)) hs.le).trans (h₀.trans (by linarith))
  have h₁ := ha _ hc
  rw [map_smul,map_smul,he] at h₁
  exact unscale16 hr hd h₁

theorem marked_radialRatio (q : Plan β) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        Alarm.Thermal.Slender t → ∀ {κ : ℝ}, κ ≤ b → ∀ z x,
          ‖weightedColumn κ (Real.exp t) x (markedColumnRatio (h.contact hl ht) z x)‖ ≤ C := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨D,η,hD,hη,hp⟩ := Alarm.Thermal.ratio_profile q.beta hc
  let b := η/16
  have hb : 0 < b := by unfold b; positivity
  have he : 8*b < η := by unfold b;linarith
  have hf := Alarm.Thermal.factor_pos he
  refine ⟨b/8,Alarm.Thermal.factor b η * D,by positivity,by positivity,?_⟩
  intro P W φ B A m s w h₀ l hl t ht hs κ hk z x
  let a := h₀.contact hl ht
  have hy : a.S = Real.exp t^2 := h₀.true_arc_time hl ht
  have heq : ratioSource a x = Alarm.Thermal.ratioPlain (matrixHeat _ h₀.cube) t x := by
    rw [ratioSource,RealAxis.HeatSymbol.screened_apply,←a.corr_eq]
    change Alarm.Thermal.ratioPlain (matrixHeat _ h₀.cube) (-(-t)) x = _
    rw [neg_neg]
  have h₁ : Alarm.Thermal.Profile (a.G z (ratioSource a x)) x
      (Real.exp t) (D/radiusTime t) η := by
    rw [heq]
    exact hp hs h₀.cube (a.medium h₀.cube z rfl hy)
      (h₀.prior_prepared hl ht (Real.exp_pos _) hy z) x
  have hr := Real.exp_pos t
  have h₂ := (weightedColumn_reverse hr hs.1 hb.le (by linarith only [hk,hb] :
    3*κ ≤ 2*b/3) x _).trans (h₁.weighted hr hs.1 hb.le he)
  change ‖weightedColumn κ (Real.exp t) x (markedColumnRatio a z x)‖ ≤ _
  rw [markedColumnRatio,weightedColumn,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg a.base_pos.le]
  refine (mul_le_mul (marked_base a) h₂ (norm_nonneg _) a.positive.le).trans_eq ?_
  rw [hy,radiusTime]
  field_simp

theorem marked_eighthRatio (q : Plan β) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
        {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        Alarm.Thermal.Slender t → ∀ {κ : ℝ}, κ ≤ b → ∀ z,
        PowerArc16 (h.contact hl ht) z (A^(inputPower θ 0)) (ratioConst+1) →
        ∀ x, ScaledEighth (markedColumnRatio (h.contact hl ht) z x) x (4*κ) (Real.exp t)
          (gradientSize A θ) := by
  obtain ⟨b,C,hb,hC,hw⟩ := marked_radialRatio (Ω:=Ω) q
  refine ⟨b/64,by positivity,?_⟩
  intro θ hθ hu
  filter_upwards [input_allowance hθ hu 0 C,eventually_ge_atTop (1:ℝ)] with A ha hA
  intro P W φ B m s w h l hl t ht hs κ hk z hz x
  have hr := Real.exp_pos t
  have hd := le_self_pow₀ (Real.one_le_rpow hA (inputPower_pos hθ 0).le) (by decide : (8:ℕ) ≠ 0)
  have hx := marked_sixteenRatio _ z x hr (h.true_arc_time hl ht) hs.1 hd hz
  have h₁ := hw h hl ht hs (show 14*(4*κ) ≤ b by linarith only [hk,hb]) z x
  have he := ScaledSixteenth.interpolate (u:=markedColumnRatio (h.contact hl ht) z x) (x:=x)
    (C:=C) hr (le_refl (14*(4*κ))) ha.1 zero_lt_one
    (by simpa only [one_pow,mul_one] using hx)
    (by simpa only [mul_one] using h₁) ha.2.2.2.2
  simpa only [one_pow,mul_one] using he

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedDriftGreenInstRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2


/-- Exponential comparison for the actual heat-weighted columns at scale t.
The prefactor tracks the local L² size of the column and is independent of
the microscopic potentials. -/
theorem drift_marked_columnsRatio (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {D : ℝ}, 0 ≤ D → ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        (Real.exp t)^2*‖s.potentialAt l w z (u:H)-s.potentialAt l w z' (u:H)‖ ≤ D*‖(u:H)‖) →
      let a := h.contact hl ht
      ‖a.G z (ratioSource a y) - a.G z' (ratioSource a y)‖ ≤
        C*(Real.exp t)⁻¹^2*(Real.exp (-(γ*(R/Real.exp t)))+D) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.ratio_drift_shell q.beta hc
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx D hD z z' he a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2*heatRatio := by have := heatRatio_pos; positivity
  let p := a.medium h.cube z rfl hy
  let p' := a.medium h.cube z' rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have h₂ : Decay.Prepared p'.U r heatCost := h.prior_prepared hl ht hr hy z'
  let ρ := R/5/r
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hxy : dist x y ≤ ρ/48*r := by
    refine hx.trans_eq ?_
    unfold ρ
    field_simp
    ring
  have hh (u : UnitTorusDomain) (hu : Screen.Supported u (testing (ρ*r) x)) :
      r^2*‖p.U (u:H)-p'.U (u:H)‖ ≤ D*‖(u:H)‖ := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  rw [ratioSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) y,
    show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 ht' rfl h.cube p p' h₁ h₂ hρ hxy hD hh
end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedChargeFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance markedChargeSpaceRatio : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedChargeBorelRatio : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

def markedDensityRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :=
  (((a.base^2)⁻¹:ℝ):ℂ) * ⟪markedColumnRatio a z p.1,T (markedColumnRatio a z p.2)⟫_ℂ

theorem markedDensity_normRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    ‖markedDensityRatio a z T p‖ =
      (a.base^2)⁻¹ * ‖⟪T (markedColumnRatio a z p.2),markedColumnRatio a z p.1⟫_ℂ‖ := by
  rw [markedDensityRatio,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← inner_conj_symm,Complex.norm_conj]

def markedJumpRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :=
  -((a.S^3:ℝ):ℂ) * markedDensityRatio a z T p

theorem marked_jump_normRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    ‖markedJumpRatio a z T p‖ = a.S^3 * ‖markedDensityRatio a z T p‖ := by
  rw [markedJumpRatio,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by have := a.positive; positivity)]

theorem marked_jump_eqRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    markedJumpRatio a z T p = -((a.S^3:ℝ):ℂ) *
      ⟪a.G z (ratioSource a p.1),T (a.G z (ratioSource a p.2))⟫_ℂ := by
  rw [markedJumpRatio,markedDensityRatio,markedColumnRatio,markedColumnRatio,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  have hb := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  push_cast
  field_simp
  ring

structure MarkedPricesRatio (h : s.Room w) (a : Contact (ℕ → Ω) β) (k : ℕ)
    (z : ℕ → Ω) (κ r C : ℝ) (F : ℕ → ℝ) : Prop where
  plain : ∀ x, Cost (weightedColumn (4*κ) r x (markedColumnRatio a z x)) C
  early : ∀ i < k, ∀ x,
    ActiveCost (h.activeZone i z) (gradientHeat s i (markedColumnRatio a z x)) x (4*κ) r (F i)

theorem marked_kernelRatio (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k → ∀ d : H, ∀ (a : Contact (ℕ → Ω) β)
      {κ r C : ℝ} {F : ℕ → ℝ}, 0 ≤ κ → 0 < r → h.MarkedPricesRatio a k z κ r C F →
      ∀ p : PT,
      ‖markedDensityRatio a z (h.jointRate π k z d) p‖ ≤
        (a.base^2)⁻¹ * h.weighted_fee π k z d (4*κ) r p.2 C F *
          Real.exp (-(8*κ)*(dist p.1 p.2/r)) := by
  filter_upwards [h.weighted_noise π hk] with z hz
  intro he d a κ r C F hκ hr hcol p
  rw [← h.frozenSafe_eq hk] at he
  rw [markedDensity_normRatio,← h.frozenNoise_eq π k z,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw := hz (h.frozenSafe_good he) d (by positivity : 0 ≤ 4*κ) hr
    (hcol.plain p.2) (hcol.plain p.1) (fun i hi => hcol.early i hi p.2)
    (fun i hi => hcol.early i hi p.1)
  rw [show 2*(4*κ) = 8*κ by ring,dist_comm p.2 p.1] at hw
  exact hw
/-- Spatial fourth moments of the two solution columns and weighted L² costs
of the actual amplitudes written at earlier layers. -/
structure MarkedChargesRatio (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r P : ℝ) (Q : UnitTorus → H → H) (L : ℝ) where
  C : ℝ
  F : ℕ → ℝ
  columns : h.MarkedPricesRatio a k z κ r C F
  total : ∀ d : H, (a.base^2)⁻¹ * (|w.2.1.2.1| * ‖π 0 d‖ * Real.sqrt C +
    ∑ i ∈ Finset.range k, (fee) i * Spatial.Gate.energy (h.incidence π i z d) *
      Real.sqrt (F i)) ≤ P * ‖d‖
  far : ∀ c e : UnitTorus, L < dist c e → ∀ d : H,
    (a.base^2)⁻¹ * h.weighted_fee π k z (Q c d) (-(4*κ)) r c C F ≤
      P * ‖d‖ * Real.exp (2*κ*(dist c e/r))

theorem marked_chargesRatio (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β)
      {κ r P L : ℝ} {Q : UnitTorus → H → H},
      0 ≤ κ → 0 < r → 0 ≤ P → 2*r ≤ L → h.MarkedChargesRatio π k z a κ r P Q L →
      let f := fun d p => markedDensityRatio a z (h.jointRate π k z d) p
      (∀ d : H, ∀ p : PT, ‖f d p‖ ≤ P * ‖d‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))) ∧
        ∀ c e : UnitTorus, L < dist c e → ∀ d : H, ∀ p : PT, dist p.1 e ≤ r/2 →
          ‖f (Q c d) p‖ ≤ P * ‖d‖ * Real.exp (-κ*(dist c e/r)) *
            Real.exp (-κ*(dist p.1 p.2/r)) := by
  filter_upwards [h.marked_kernelRatio π hk] with z hz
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
theorem charged_markedRatio (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hk : 0 < κ) (hcol : ∀ x, HeatedColumn s k (markedColumnRatio a z x) x (4*κ) r U T) :
    h.MarkedPricesRatio a k z κ r U (sparsePrice s k (by positivity : 0 < 4*κ) r b C T) := by
  refine ⟨fun x => (hcol x).plain,fun i hi x => ?_⟩
  exact ((h.charged_column hj hr hu hb hc ha ha (by positivity) (hcol x)).previous i hi).mono
    Set.subset_union_left

variable {Q : UnitTorus → H → H} {L D G P₀ : ℝ}

theorem heated_markedRatio (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hk : 0 < κ) (hG : 0 ≤ G)
    (hcol : ∀ x, HeatedColumn s k (markedColumnRatio a z x) x (4*κ) r U T)
    (hd : h.PerturbationBounds π k z κ r D G Q L)
    (hP : (a.base^2)⁻¹ * packageCost q.setup (by positivity : 0 < 4*κ) r C T U D G ≤ P₀) :
    Nonempty (h.MarkedChargesRatio π k z a κ r P₀ Q L) := by
  have hk' : 0 < 4*κ := by positivity
  refine ⟨⟨U,sparsePrice s k hk' r b C T,
    h.charged_markedRatio hj hr hu hb hc ha hk hcol,?_,?_⟩⟩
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
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedJumpFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance markedJumpSpaceRatio : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedJumpBorelRatio : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

/-- Spatial estimate at a single observation radius, uniform in the direction.
The index of the last noise coordinate may come from either grid. -/
def LocalMarkedRatio (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (x : UnitTorus) (u : Directions n),
    (∀ i, Supported (u i) (closedBall x (2*r))) →
      ‖markedJumpRatio a z (h.jointRate (coord n) k z u) p‖ ≤
        G * (Real.exp (-κ*(dist x p.1/r)) * ‖u‖)

open Spatial.Fourth
open private local_price from Critical.AnnulusFreeCrudeJump
open private local_scale_eighth from Critical.AnnulusFreeCrudeColumns

/-- At the center use the unrestricted derivative. For remote inputs
the projection fixes every direction supported on its own ball. -/
theorem local_markedRatio (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y →
        h.MarkedChargesRatio (coord n) k z a
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.LocalMarkedRatio n k z a κ r (Real.exp (4*κ)*Y) := by
  filter_upwards [h.marked_chargesRatio (coord n) hk] with z hz
  intro hs a κ r Y hκ hr ha hY hc p x u hu
  obtain ⟨hall,hfar⟩ := hz hs a
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [marked_jump_normRatio]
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

theorem LocalMarkedRatio.parts (hh : h.LocalMarkedRatio n k z a κ r G) (p : Atom)
    {ι : Type*} (I : Finset ι) (x : ι → UnitTorus) (U : ι → Directions n)
    (u : Directions n) (hu : ∑ j ∈ I, U j = u)
    (hs : ∀ j ∈ I, ∀ i, Supported (U j i) (closedBall (x j) (2*r))) :
    ‖markedJumpRatio a z (h.jointRate (coord n) k z u) p‖ ≤
      G * ∑ j ∈ I, Real.exp (-κ*(dist (x j) p.1/r)) * ‖U j‖ := by
  have he : markedJumpRatio a z (h.jointRate (coord n) k z u) p =
      ∑ j ∈ I, markedJumpRatio a z (h.jointRate (coord n) k z (U j)) p := by
    rw [←hu]
    simp only [markedJumpRatio,markedDensityRatio,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hh p (x j) (U j) (hs j hj))

theorem LocalMarkedRatio.mono (hz : h.LocalMarkedRatio n k z a κ r G) (hg : G ≤ Y) :
    h.LocalMarkedRatio n k z a κ r Y := by
  intro p x u hu
  exact (hz p x u hu).trans (mul_le_mul_of_nonneg_right hg (by positivity))
/-- Only the single-sample column data at the observation scale are needed.
In particular there is no condition on later perturbations. -/
def MarkedColumnsRatio (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r C G : ℝ) : Prop :=
  (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
    ThinPrefix s.grid (fun l => h.frozenMask l z) k (d+2) C) ∧
  h.EnergyBound (coord n) k (w.2.1.2.1*G) z ∧
  h.beamLedger n k z (κ/8) r (w.2.1.2.1*G) (4*r) ∧
  ∀ x, ScaledEighth (markedColumnRatio a z x)
    x (4*κ) r G

variable {C : ℝ}

theorem MarkedColumnsRatio.charges [NeZero n] (hz : h.MarkedColumnsRatio n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hp : columnAllowance q.setup (by positivity : 0 < κ/8) C G G ≤ G^3) :
    Nonempty (h.MarkedChargesRatio (coord n) k z a
      (κ/8) r (w.2.1.2.1*G^3/r^6) (fun x u => beams n x (2*r) u) (4*r)) := by
  obtain ⟨⟨d,hd,hd',ht⟩,hE,hL,hcol⟩ := hz
  have hk' : 0 < κ/8 := by positivity
  have h₁ := h.package_ready hj hk' hr hε (mul_nonneg hg hG) hE hL
  have h₂ := dimension_fee q.setup hk' hr hu ha hG hg hC (pow_nonneg hG 3) hp
  have h₃ := h.heated_markedRatio (coord n) hj hr hu hd hd' hC hs ht hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hG))
    (fun x => (local_scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat hj hr hs (by positivity)) h₁ h₂
  rw [show 4*r/2 = 2*r by ring] at h₃
  exact h₃

def GlobalMarkedRatio (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (u : Directions n),
    ‖markedJumpRatio a z (h.jointRate (coord n) k z u) p‖ ≤
      G * ‖u‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))


theorem global_markedRatio (h : s.Room w) (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y T : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y → Y ≤ T →
        h.MarkedChargesRatio (coord n) k z a
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.GlobalMarkedRatio n k z a κ r T := by
  filter_upwards [h.marked_chargesRatio (coord n) hk] with z hz
  intro hs a κ r Y T hκ hr ha hY hT hc p u
  obtain ⟨hall,_⟩ := hz hs a
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [marked_jump_normRatio]
  have hp := a.positive
  refine (mul_le_mul_of_nonneg_left (hall u p) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [← mul_assoc,← mul_assoc,he]
  gcongr


theorem LocalMarkedRatio.exterior (hh : h.LocalMarkedRatio n k z a κ r G) (hr : 0 < r)
    (hu : r ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G)
    (p : Atom) (M : ℝ) (u : Directions n) (hs : ∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) :
    ‖markedJumpRatio a z (h.jointRate (coord n) k z u) p‖ ≤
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
end
