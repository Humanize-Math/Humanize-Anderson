import PaperAlignment.PowerSigmaColumns
import PaperAlignment.PowerMarkedBuffer
import PaperAlignment.PowerMarkedPhysical
import PaperAlignment.PowerMarkedDerivative
import PaperAlignment.PowerMarkedCrude
import PaperAlignment.PowerMarkedFaceFinal

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedBufferFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance markedBufferSpaceRatio : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedBufferBorelRatio : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

open Spatial.Fourth
open private local_price from Critical.AnnulusFreeCrudeJump
open private local_scale_eighth from Critical.AnnulusFreeCrudeColumns
variable {g Z C d₀ : ℝ}

theorem MarkedColumnsRatio.wide_charges [NeZero n] (hz : h.MarkedColumnsRatio n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ d₀*r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hd₀ : 0 ≤ d₀) (hp : columnAllowanceWide q.setup (by positivity : 0 < κ/8) C G G d₀ ≤ G^3) :
    Nonempty (h.MarkedChargesRatio (coord n) k z a
      (κ/8) r (w.2.1.2.1*G^3/r^6) (fun x u => beams n x (2*r) u) (4*r)) := by
  obtain ⟨⟨d,hd,hd',ht⟩,hE,hL,hcol⟩ := hz
  have hk' : 0 < κ/8 := by positivity
  have h₁ := h.package_ready_wide hj hk' hr hε hd₀ (mul_nonneg hg hG) hE hL
  have h₂ := dimension_fee_wide q.setup hk' hr hu ha hG hg hC (pow_nonneg hG 3) hp
  have h₃ := h.heated_markedRatio (coord n) hj hr hu hd hd' hC hs ht hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hG))
    (fun x => (local_scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat hj hr hs (by positivity)) h₁ h₂
  rw [show 4*r/2 = 2*r by ring] at h₃
  exact h₃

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
local instance markedPhysicalFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

def MarkedExteriorRatio (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (M : ℝ) (u : Directions n), (∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) →
    ‖markedJumpRatio a z (h.jointRate (coord n) k z u) p‖ ≤
      G * (packing (κ/2) * (Real.exp (κ/2) * Real.exp (-(κ/2)*M) * ‖u‖))

section
omit [StandardBorelSpace Ω] [Nonempty Ω]
def HilbertMarkedRatio (h : s.Room w) (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (u : FullNoise),
    ‖markedJumpRatio a z (h.jointRate noiseSlot k z u) p‖ ≤
      G * ‖u‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r)) ∧
    ∀ M : ℝ, (∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) →
      ‖markedJumpRatio a z (h.jointRate noiseSlot k z u) p‖ ≤
        G * (packing (κ/2) * (Real.exp (κ/2) * Real.exp (-(κ/2)*M) * ‖u‖))

theorem hilbert_markedRatio {n : ℕ} (hj : j ≤ s.grid.k) (hn : j < n) {z : ℕ → Ω}
    {a : Contact (ℕ → Ω) β} {κ r G : ℝ} (hG : 0 ≤ G)
    (hg : h.GlobalMarkedRatio n j z a κ r G) (he : h.MarkedExteriorRatio n j z a κ r G) :
    h.HilbertMarkedRatio j z a κ r G := by
  intro p u
  rw [h.noise_rate hj hn]
  constructor
  · exact (hg p _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (firstSlots_norm n u) hG) (Real.exp_pos _).le)
  intro M hM
  exact (he p M (firstSlots n u) (fun i => hM i.val)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (firstSlots_norm n u) (by positivity)) (packing_nonneg _)) hG)


end

open private bounded_pair from PaperAlignment.PowerGradientRiesz
open Shot
omit [StandardBorelSpace Ω] [Nonempty Ω]
variable (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
  (p : Atom) (e : ℂ →L[ℝ] ℝ)

def markedResponseRatio : FullNoise →L[ℝ] ℂ :=
  (-((a.S^3:ℝ):ℂ)) •
    ((((innerSL ℂ (a.G z (ratioSource a p.1))).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (a.G z (ratioSource a p.2)))).restrictScalars ℝ).comp
      (h.jointRate noiseSlot k z))

def markedGradientRatio : FullNoise :=
  (InnerProductSpace.toDual ℝ FullNoise).symm (e.comp (h.markedResponseRatio k z a p))

theorem marked_pairRatio (u : FullNoise) :
    ⟪h.markedGradientRatio k z a p e,u⟫_ℝ = e (markedJumpRatio a z (h.jointRate noiseSlot k z u) p) := by
  rw [markedGradientRatio,InnerProductSpace.toDual_symm_apply,marked_jump_eqRatio]
  rfl

variable {h k z a p e} {κ r G : ℝ}

theorem HilbertMarkedRatio.response (hs : h.HilbertMarkedRatio k z a κ r G) (hg : 0 ≤ G)
    (p : Atom) (e : ℂ →L[ℝ] ℝ) (he : ‖e‖ ≤ 1) :
    ‖h.markedGradientRatio k z a p e‖ ≤ G * Real.exp (-(2*κ)*(dist p.1 p.2/r)) ∧
    ∀ M : ℝ, ‖(noiseRegion (ball p.1 (M*r))ᶜ measurableSet_ball.compl).orthogonalProjection
        (h.markedGradientRatio k z a p e)‖ ≤
      G*(packing (κ/2)*(Real.exp (κ/2)*Real.exp (-(κ/2)*M))) := by
  have hu (u : FullNoise) : ‖⟪h.markedGradientRatio k z a p e,u⟫_ℝ‖ ≤
      ‖markedJumpRatio a z (h.jointRate noiseSlot k z u) p‖ := by
    rw [marked_pairRatio]
    exact (e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  constructor
  · apply bounded_pair (by positivity)
    exact (hu _).trans ((hs p _).1.trans_eq (by ring))
  intro M
  let V := noiseRegion (ball p.1 (M*r))ᶜ measurableSet_ball.compl
  let v := V.orthogonalProjection (h.markedGradientRatio k z a p e)
  have := packing_nonneg (κ/2)
  apply bounded_pair (by positivity)
  rw [V.inner_orthogonalProjection_eq_of_mem_right v]
  refine (hu _).trans (((hs p v).2 M (noiseRegion_mem.mp v.property)).trans_eq ?_)
  change G*(packing (κ/2)*(Real.exp (κ/2)*Real.exp (-(κ/2)*M)*‖v‖)) = _
  ring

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
local instance markedDerivativeFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Lens.Annular
open scoped ScoreNoise
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (p : Atom)

def markedEntryRatio (T : UnitTorusOperator) :=
  ((a.S^3:ℝ):ℂ) * ⟪ratioSource a p.1,(T - a.a.shortGreen a.s) (ratioSource a p.2)⟫_ℂ

theorem marked_entry_eqRatio : markedEntryRatio a p (a.G z) =
    ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (show 0 < a.S*heatRatio by have hs := a.positive; have := heatRatio_pos; positivity) (a.field z) p := by
  have he : a.G z - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  rw [markedEntryRatio,he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← a.a.sym_short,ratioSource,ratioSource,a.frozen_free.inverse_apply,a.frozen_free.inverse_apply]
  rfl

theorem marked_entry_derivRatio {F : ℝ → UnitTorusOperator} {D : UnitTorusOperator}
    (hf : HasDerivAt F (MotionData.sandwich (a.G z) D) 0) :
    HasDerivAt (fun r => markedEntryRatio a p (F r)) (markedJumpRatio a z D p) 0 := by
  let L := (((innerSL ℂ (ratioSource a p.1)).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (ratioSource a p.2))).restrictScalars ℝ)
  have he := (L.hasFDerivAt.comp_hasDerivAt 0 (hf.sub_const (a.a.shortGreen a.s))).const_mul
    ((a.S^3:ℝ):ℂ)
  have hh : ((a.S^3:ℝ):ℂ) * L (MotionData.sandwich (a.G z) D) = markedJumpRatio a z D p := by
    change ((a.S^3:ℝ):ℂ) * ⟪ratioSource a p.1,(-(a.G z*D*a.G z)) (ratioSource a p.2)⟫_ℂ = _
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      inner_neg_right,← Shot.green_symm,marked_jump_eqRatio,mul_neg,neg_mul]
  rw [← hh]
  exact he

variable {a z p} {k : ℕ} (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k)

def physicalLineRatio (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k)
    (z : ℕ → Ω) (u : FullNoise) (p : Atom) (r : ℝ) :=
  let a := h.contact hk ht
  let c := Lens.Annular.model a
  markedEntryRatio a p (green c.a c.L ((h.potential_factor hk).choose
    (h.tape k z + r • h.combined noiseSlot k u)))

theorem physical_line_derivativeRatio :
    let a := h.contact hk ht
    ∀ᵐ z ∂ν₀, ∀ (u : FullNoise) (p : Atom),
      h.physicalLineRatio hk ht z u p 0 =
        ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (show 0 < a.S*heatRatio by have hs := a.positive; have := heatRatio_pos; positivity) (a.field z) p ∧
      HasDerivAt (h.physicalLineRatio hk ht z u p)
        (markedJumpRatio a z (h.jointRate noiseSlot k z u) p) 0 := by
  intro a
  let c := Lens.Annular.model a
  let g := h.jointInput noiseSlot hk
  filter_upwards [g.value,g.derivative] with z hz hd
  intro u p
  have he : (h.potential_factor hk).choose (h.tape k z) = a.b.V z :=
    hz.trans (h.potential k z)
  constructor
  · rw [← marked_entry_eqRatio]
    change markedEntryRatio a p (green c.a c.L ((h.potential_factor hk).choose
      (h.tape k z + (0:ℝ) • h.combined noiseSlot k u))) = _
    rw [zero_smul,add_zero,he,c.val]
  · have hh := weak_green_line (a:=z) c g.lip he hd (h.combined noiseSlot k u)
    rw [jointRate,dif_pos hk]
    exact marked_entry_derivRatio a z p hh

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
local instance markedCrudeFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot
open private bounded_pair from PaperAlignment.PowerGradientRiesz


theorem marked_budgetRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (hu : a.S ≤ 1)
    (D : UnitTorusOperator) (p : Atom) :
    ‖markedJumpRatio a z D p‖ ≤ (ratioConst/β)^2*a.S*‖D‖ := by
  have ha := a.positive
  have hb := a.pos
  have hp := ratio_const_nonneg
  have he (x : UnitTorus) : ‖a.G z (ratioSource a x)‖ ≤ (ratioConst/β)/a.S := by
    have hc : ‖ratioSource a x‖ ≤ ratioConst/a.S^2 := by
      have hh := ratio_particle_bound a hu x
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
      exact (le_div_iff₀' (by positivity)).mpr hh
    refine ((a.G z).le_opNorm _).trans ((mul_le_mul (a.solve z).choose_spec.2 hc
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  rw [marked_jump_eqRatio,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (he p.1) ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (he p.2) (norm_nonneg _))) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  field_simp
  <;> ring

theorem T_grad_marked_crudeRatio (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ 0 → ∀ (z : ℕ → Ω) (p : Atom),
        let a := h.contact hk ht
        (∀ u : FullNoise, ‖markedJumpRatio a z (h.jointRate noiseSlot k z u) p‖ ≤
          Real.exp ((historyExponent m+17)*A)*‖u‖) ∧
        ∀ e : ℂ →L[ℝ] ℝ, ‖e‖ ≤ 1 →
          ‖h.markedGradientRatio k z a p e‖ ≤ Real.exp ((historyExponent m+17)*A) := by
  let L := (ratioConst/β)^2
  have hl : 0 ≤ L := by unfold L; positivity
  filter_upwards [coord_small (W:=W) (B:=B) φ m,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (L*(β/2)^2)),
    (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius).eventually
      (gt_mem_nhds (show (0:ℝ)*φ.radius < 1/2 by norm_num))]
    with A ha hL hε
  intro s x h k hk t ht hu z p a
  have he : h.data.i.ε * φ.radius < 1/2 := by
    have hr : h.data.i.ε = Real.exp (-A) := by
      simpa only [neg_neg] using record_scale h.pos x
    rw [hr]
    exact hε
  have hs : a.S ≤ 1 := by
    rw [show a.S = _ from h.true_arc_time hk ht]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hu)
  have hc := (h.jointRate_bound (coord (k+1)) hk z).trans (ha h he _ _ hk)
  have h₁ (u : FullNoise) : ‖markedJumpRatio a z (h.jointRate noiseSlot k z u) p‖ ≤
      Real.exp ((historyExponent m+17)*A)*‖u‖ := by
    rw [h.noise_rate hk (Nat.lt_succ_self k)]
    have hb := ((h.jointRate (coord (k+1)) k z).le_opNorm (firstSlots (k+1) u)).trans
      (mul_le_mul hc (firstSlots_norm _ _) (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    refine (marked_budgetRatio a z hs _ p).trans ((mul_le_mul
      (mul_le_of_le_one_right hl hs) hb (norm_nonneg _) hl).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hL
      (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le)).trans_eq ?_) (norm_nonneg _)
    rw [Shot.speed,← Real.exp_add]
    congr 1
    ring
  refine ⟨h₁,?_⟩
  intro e he
  apply bounded_pair (Real.exp_pos _).le
  rw [marked_pairRatio]
  exact ((e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)).trans (h₁ _)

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
local instance markedFaceFinalFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel




open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

/-- The directional derivative acts on the actual shifted tape. The gradient
lives in the full Hilbert sum of the noise spaces, including the raw field. -/
def FaceGradientRatio (h : s.Room w) {t : ℝ} (y : MarkSite s t) (z : ℕ → Ω) (κ G : ℝ) : Prop :=
  let k := y.k
  let a := h.contact y.bound y.arc
  let r := Real.exp t
  ∀ (p : Atom) (e : ℂ →L[ℝ] ℝ), ‖e‖ ≤ 1 →
    let g := h.markedGradientRatio k z a p e
    h.physicalLineRatio y.bound y.arc z 0 p 0 =
      ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (show 0 < a.S*heatRatio by have hs := a.positive; have := heatRatio_pos; positivity) (a.field z) p ∧
    (∀ u : FullNoise, HasDerivAt (fun b => e (h.physicalLineRatio y.bound y.arc z u p b))
      ⟪g,u⟫_ℝ 0) ∧
    ‖g‖ ≤ G * Real.exp (-(2*κ)*(dist p.1 p.2/r)) ∧
    ∀ M : ℝ, ‖(noiseRegion (ball p.1 (M*r))ᶜ measurableSet_ball.compl).orthogonalProjection g‖ ≤
      G*(packing (κ/2)*(Real.exp (κ/2)*Real.exp (-(κ/2)*M)))

end Room
end Gauge
end Critical.Shield.Method.Vary
end
