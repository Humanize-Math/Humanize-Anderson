import Critical.SpatialRestartOrbitFrostStartGrid
import Critical.SpatialRestartSlabChoices
import Critical.SpatialRestartSlabAligned
import Critical.SpatialRestartSlabSpacing
import Critical.SpatialRestartMacroDuty
import Critical.SpatialRestartOrbitFrostBudget
import Critical.TangentDuoTransfer
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostPatchedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Earlier levels are silent inside the ball only until the inserted
filters have a common heat preimage. -/
theorem frost_patched (q : Plan β) :
    ∃ D κ γ : ℝ, 0 < D ∧ 0 < κ ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      128*b.S ≤ a.S → ∀ (z : ℕ → Ω) (x : UnitTorus),
      h.Vacant z x (A^2*Real.exp t) (2*(b.S/16)) i j →
      ∃ g, Board.LocalLeg (warm_pos b.positive) g x (A^2*Real.exp t) κ (D*A/b.S^2) ∧
        ‖returned a b z (frostPulse a x)-g‖ ≤ D*A/b.S^2*Real.exp (-(γ*A^2)) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.frost_shell q.beta hc
  obtain ⟨F,η,hF,hη,hw⟩ := Shot.frostExit_price q.beta hc
  let L := |q.setup.loss.K*q.setup.M|
  let κ := η/12
  let γ := min δ (1/12800)
  have hk : 0 < κ := by unfold κ; positivity
  have hg : 0 < γ := by unfold γ; positivity
  have hl : 0 ≤ L := abs_nonneg _
  let D := 1 + Real.exp κ*F + Real.exp (17*κ)*(2*L*C) + 17*L*C
  refine ⟨D,κ,γ,by unfold D; positivity,hk,hg,?_⟩
  intro Ω _ P W φ B A m s w h i j hi hj u t hu ht ha hs hR b a hb z x hv
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hn : 0 < A := s.pos
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  have hp := b.positive
  have h₀ : b.S ≤ r^2 := (show b.S ≤ 128*b.S by linarith only [hp]).trans (hb.trans_eq hy)
  have h₁ : r ≤ A^2*r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by linarith only [ha]))
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz : ‖a.G z (frostPulse a x)‖ ≤ C*r⁻¹^2 ∧
      ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*r) x) ∧
      ‖a.G z (frostPulse a x) - (v:H)‖ ≤ C*r⁻¹^2*Real.exp (-(δ*A^2)) := by
    have hz' := (hf hr hs.1 hs.2 (show 0<a.S/512 by have := a.positive; positivity) (by rw [hy]) h.cube p h₂ a.base_pos (hy.symm.trans_le hb') x).2
    exact ⟨hz'.1,hz'.2 (A^2) (sq_nonneg _)⟩
  obtain ⟨hd,v,hs',he⟩ := hz
  have h₃ : Real.exp (-(δ*A^2)) ≤ Real.exp (-(γ*A^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have htight := h.patch_source hi hj hu ht ha z x hv hC.le hg.le (min_le_right _ _) h₀
    (a.G z (frostPulse a x)) hd hs' (he.trans (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  obtain ⟨g,hg₁,hg₂⟩ := Board.tight_local htight (by positivity) hR hk.le
  have hf' : Board.LocalLeg (warm_pos b.positive) (frostExit a b x z) x r η (F/b.S^2) := by
    have hh : Alarm.Thermal.Slender (-a.s) := by
      change Alarm.Thermal.Slender (-(-t)); rwa [neg_neg]
    have hh' : Real.exp (-a.s) = r := by change Real.exp (-(-t)) = _;rw [neg_neg]
    rw [←hh']
    exact hw a b h.cube rfl rfl hh hb z (h.prior_prepared hj ht (Real.exp_pos _) rfl z) x
  refine ⟨frostExit a b x z - g,((hf'.enlarge hr h₁ hR hη.le).sub hg₁).increase ?_,?_⟩
  · have hd' : Real.exp κ*F + Real.exp (17*κ)*(2*L*C)*A ≤ D*A := by
      have hh : 1 ≤ A := by linarith only [ha]
      have h₄ : Real.exp κ*F ≤ Real.exp κ*F*A := le_mul_of_one_le_right (by positivity) hh
      unfold D
      linarith only [h₄,hn,show 0 ≤ 17*L*C*A by positivity]
    exact le_trans (le_of_eq (by unfold κ L; ring)) (div_le_div_of_nonneg_right hd' (sq_nonneg b.S))
  · rw [returned_frostExit,sub_sub_sub_cancel_left,norm_sub_rev]
    have h₄ : 17*L*C ≤ D := le_add_of_nonneg_left (by positivity)
    exact hg₂.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hn.le) (sq_nonneg _))
      (Real.exp_pos _).le)

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance orbitPatchPriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitPatchPriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)


def frostValue (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (r : s.Shot y) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) :=
  let f := fun x z => returned (h.contact hl ht) (h.contact r.bound r.arc) z
    (frostPulse (h.contact hl ht) x)
  b.earlierRead k X v a r (f p.1) (f p.2)

/-- The screened observable at an earlier time with both input columns returned
along the actual masked path. The earlier heat test alone pays for this part. -/
theorem frost_estimate (q : Plan β) :
    ∃ B₀ D γ : ℝ, 0 ≤ B₀ ∧ 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {θ A B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l : ℕ} {y : ℝ} (r : s.Shot y) {X : Column} {v : Input} {a c H Y : ℝ},
      b.EarlierSize k X v a H c → ReadySwitch s → 1/β ≤ Real.exp A →
      2 ≤ A → s.grid.firstFace y ≤ l → ∀ (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 → 128*(h.contact r.bound r.arc).S ≤ radiusTime t →
      ∀ p : Ends, ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (Seed.product P : Measure (ℕ → Ω)) →
      HeatRows μ (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y →
      (∀ᵐ z ∂μ, priorShot (h:=h) r l t p z) →
        Capped μ 128 (b.frostValue k X v a r hl ht p)
          (B₀*A^10*(radiusTime t/(h.contact r.bound r.arc).S)^5*Y/radiusTime t^3 +
            crossFee A c D γ (h.contact r.bound r.arc).S*H) := by
  obtain ⟨D,κ,γ,hD,hκ,hγ,hp⟩ := Room.frost_patched q
  refine ⟨D^2*radialCost hκ,D,γ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),hD,hγ,?_⟩
  intro Ω _ _ _ P W φ m θ A B D₀ w s h b k l y r X v a c H Y hc hr hβ ha hil hl t ht hs hR hb
    p μ _ hμ hrow hv
  have hh : radiusTime t = (h.contact hl ht).S := by
    change radiusTime t = RealAxis.HeatSymbol.time (-t)
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hf := hp h hil hl r.arc ht ha hs hR (hb.trans_eq hh)
  exact hc.transported r hr hβ hD hκ hγ hμ hrow hR
    (hv.mono fun z hz => hf z p.1 (hz p.1 (.inl rfl)))
    (hv.mono fun z hz => hf z p.2 (hz p.2 (.inr rfl)))


open RealAxis.HeatSymbol (time)
variable {b}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Spaced.frost_prior {D : ℝ} {n o : ℕ} (hP : b.Spaced t D n l) (hl : l < s.grid.k)
    (ht : t ∈ s.grid.arc l) (ho : l ≤ o) (ha' : 512 ≤ A) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < l,
      (∀ a, b.containsReading t D (pick a)) ∧
      (∀ a, 128*s.grid.t (pick a+1) ≤ radiusTime t ∧
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (pick a+1)) ∧
      ∀ p : Ends, ∀ z, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A →
        ∃ a, priorShot (h:=h) (s.full_trial (Nat.succ_le_of_lt (hi a) |>.trans_lt hl)) l t p z := by
  obtain ⟨pick,hp,h₂⟩ := hP
  have h₀ (a) : pick a < l := (hp a).2.1
  have h₁ (a) : s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (pick a+1) :=
    (hp a).2.2.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [ha'] : 1 ≤ A)
        (show thermalSpan n ≤ panelPower n by unfold thermalSpan panelPower; omega))
      (s.grid.pos _).le)
  have he : Real.exp t ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hh : time (-t) ≤ time (-(s.grid.logPoint (l+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,time,neg_neg] at hh
    exact (Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr hh
  refine ⟨pick,h₀,fun a => (hp a).1,fun a => ⟨?_,h₁ a⟩,?_⟩
  · have hh := (s.grid.onArc hl.le ht).before
    change s.grid.t l ≤ time (-t) at hh
    rw [time,neg_neg] at hh
    have hu : s.grid.t (l+1) ≤ 4*radiusTime t :=
      (s.grid.step l hl).2.trans (mul_le_mul
        (by linarith only [q.setup.step,q.setup.small]) hh (s.grid.pos _).le (by norm_num))
    have hb := (hp a).2.2.1
    linarith only [hu,hb,mul_le_mul_of_nonneg_right ha' (s.grid.pos (pick a+1)).le]
  intro p z hz
  obtain ⟨a,hs⟩ := h.choose_earlier hl ho he p pick
    (fun a => s.grid.t (pick a+1)) (fun _ => s.grid.pos _) h₂ h₁
    (fun _ _ h₃ h₄ => s.grid.increasing (Nat.succ_le_succ h₃) ((Nat.succ_le_of_lt h₄).trans hl.le)) hz
  refine ⟨a,?_⟩
  rw [priorShot,panel_time ((Nat.succ_le_of_lt (h₀ a)).trans_lt hl),first_full s ((Nat.succ_le_of_lt (h₀ a)).trans_lt hl)]
  exact hs


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostTermReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance frostTermReportSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostTermReportBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {n o : ℕ}

theorem frost_aligned_limit {D : ℝ} {S : Set Z₀}
    (hS : MeasurableSet S)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (ho : l ≤ o)
    (hI : b.Spaced t D n l) (ha : 512 ≤ A)
    (hcloud : ∀ z ∈ S, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A)
    {Y₀ : ℝ} (p : Ends)
    (hest : ∀ i, ∀ hi : i < l, b.containsReading t D i →
      128*s.grid.t (i+1) ≤ radiusTime t →
      s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
      let r := s.full_trial ((Nat.succ_le_of_lt hi).trans_lt hl)
      let E := S ∩ {z | priorShot (h:=h) r l t p z}
      Capped ((ν₀).restrict E) 128 (b.frostValue k X v a r hl.le ht p)
        (Y₀/radiusTime t^3))
    (hchange : ∀ i, i < l → 128*s.grid.t (i+1) ≤ radiusTime t →
      s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
      Capped ((ν₀).restrict S) 16 (frostChange (h.contact hl.le ht)
        (b.earlierJet k X v a i) (b.earlierJet k X v a l) p) (Y/radiusTime t^3)) :
    Capped ((ν₀).restrict S) 16
      (h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p)
      ((((2*n:ℕ):ℝ)+1)*((Y₀+Y)/radiusTime t^3)) := by
  obtain ⟨pick,hi,hread,hb,hcov⟩ := hI.frost_prior hl ht ho ha
  let r := fun j => s.full_trial ((Nat.succ_le_of_lt (hi j)).trans_lt hl)
  let E := fun j => S ∩ {z | priorShot (h:=h) (r j) l t p z}
  have hm (j) : MeasurableSet (E j) := hS.inter (prior_meas _ _ _ _)
  let f := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
  have hf (j) : Capped ((ν₀).restrict (E j)) 16 f ((Y₀+Y)/radiusTime t^3) := by
    have hu := hest _ (hi j) (hread j) (hb j).1 (hb j).2
    have hv := (hchange _ (hi j) (hb j).1 (hb j).2).mono_measure
      (Measure.restrict_mono (show E j ⊆ S from inter_subset_left) le_rfl)
    rw [add_div]
    refine priced_difference (hm j) hu hv ?_
    intro z _
    have he := b.frost_identity k X v a (r j) hl.le ht p z
    have h₀ : b.earlierJet k X v a (pick j) =
        b.earlierJet k X v a (s.grid.firstFace (s.grid.logPoint (pick j+1))) :=
      congrArg (b.earlierJet k X v a) (first_full s ((Nat.succ_le_of_lt (hi j)).trans_lt hl)).symm
    rw [h₀]
    exact he
  have hx := covered_slots (E:=Sᶜ) E hm hf (fun z hz _ => by
    have hv := not_not.mp hz
    obtain ⟨j,hj⟩ := hcov p z (hcloud z hv)
    exact ⟨j,hv,hj⟩)
  rw [compl_compl] at hx
  refine (hx.mono_measure Measure.restrict_le_self).major ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [Set.indicator_of_mem hz]


theorem frost_aligned_report (q : Plan β) (c : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l n o : ℕ} {X : Column} {v : Input} {a N H ε t D : ℝ},
      0 ≤ H → b.EarlierSize k X v a H c → b.AlignedReadings k X v a N H ε t D →
      ReadySwitch s → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 →
      l ≤ o → b.Spaced t D n l →
      ∀ {S : Set (ℕ → Ω)}, MeasurableSet S → S ⊆ h.safe l →
      (∀ z ∈ S, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A) →
      ∀ {Y : ℝ} (p : Ends),
      (∀ i, i < l → 128*s.grid.t (i+1) ≤ radiusTime t →
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 16 (frostChange (h.contact hl.le ht)
          (b.earlierJet k X v a i) (b.earlierJet k X v a l) p) (Y/radiusTime t^3)) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 16
        (h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p)
        ((((2*n:ℕ):ℝ)+1)*((B₀*A^10*(A^(panelPower n))^5*(Real.exp (ε*N^((η₁)/2))*H)
          + H + Y)/radiusTime t^3)) := by
  obtain ⟨B₀,U,γ,h₀,_,hγ,he⟩ := frost_estimate q
  refine ⟨B₀,h₀,?_⟩
  filter_upwards [cross_small hγ c U,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (1/β)),eventually_ge_atTop (512:ℝ)] with A hc hb ha
  intro Ω _ _ _ P W φ m θ B D₀ w s h b k l n o X v a N H ε t D hH hV hP hr hl ht
    hs hR ho hI S hS hsafe hcloud Y p hchange
  refine b.frost_aligned_limit hS hl ht ho hI ha hcloud p ?_ hchange
  intro i hi hread hu hv r E
  have hh : i+1 < s.grid.k := (Nat.succ_le_of_lt hi).trans_lt hl
  have heq : s.grid.firstFace (s.grid.logPoint (i+1)) = i := first_full s hh
  have hil : s.grid.firstFace (s.grid.logPoint (i+1)) ≤ l := heq.trans_le hi.le
  have hprior : 128*(h.contact r.bound r.arc).S ≤ radiusTime t := by
    rw [panel_time hh]
    exact hu
  have hrow := (hP i hh hread).mono (Measure.restrict_mono
    ((show E ⊆ S from inter_subset_left).trans (hsafe.trans (Shot.later_safe h hil))) le_rfl)
  have hE := hS.inter (prior_meas (h:=h) r l t p)
  refine (he b r hV hr hb (by linarith only [ha]) hil hl.le ht hs hR hprior p Measure.restrict_le_self hrow
    ((ae_restrict_mem hE).mono fun _ hz => hz.2)).mono ?_
  have htime : radiusTime t ≤ s.grid.t (l+1) := by
    have hh : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  have hu' : radiusTime t ≤ 1 := by
    have hp := h.observation_time hl.le ht
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hp
    rw [RealAxis.HeatSymbol.time,neg_neg] at hp
    exact hp
  have hi' : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 h r.bound r.arc).start
  have hU := (h.contact r.bound r.arc).positive
  exact prior_cost (Alarm.Mass.pos t) hu' hU (hc hU hi') hH hrow.nonneg h₀ s.pos htime
    (by rw [panel_time hh]; exact hv)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostGridEighthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance frostGridEighthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostGridEighthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot Alarm.OffBall
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
theorem frost_grid_eighth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (cloudRate m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {K : ℝ} (hC : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ d₀ : ℝ, 32 ≤ d₀ ∧ ∀ {D : ℝ}, d₀ ≤ D →
    ∀ ε : ℝ, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      θ ≤ 1/5000000000 → CommonDecision h → ∀ {l : ℕ}, l ≤ s.grid.firstFace (-β*A) →
      ∀ (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l), -A/100 ≤ t →
      ∀ {k : ℕ} {X : Column} {v : Input} {a N H : ℝ},
      1 ≤ N → N ≤ A → 0 ≤ H →
      k = 0 ∨ s.grid.firstFace (b.grid.atTime k) ≤ s.grid.firstFace (t-D*Real.log A) →
      b.EarlierSize k X v a H (2*historyExponent m+60) →
      b.GridReadings k X v a N H ε t D →
      ∀ p : Ends, Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 8
        (h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p)
        (Real.exp (β*A/256)*H/(radiusTime t)^3) := by
  let g := β/1024
  have h₀ : 0 < g := div_pos q.beta (by norm_num)
  have hc₀ : 0 ≤ cloudRate m := by
    unfold cloudRate
    have := historyExponent_nonneg m
    positivity
  obtain ⟨C,_,hf⟩ := frozen_ready W φ m B zero_lt_one K hC hL family
  obtain ⟨γ,hγ,hop⟩ := Room.open_frost_port q
  obtain ⟨U,hU⟩ := grid_aligned q
  obtain ⟨B₀,_,hreport⟩ := frost_aligned_report q (2*historyExponent m+60)
  have hs := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (late_survey W φ m hB family hc₀ hc hT hh hδ hu hg)
  filter_upwards [hs] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨n,_,hscan⟩ := hj
  refine ⟨max 32 (thermalRange n:ℝ),le_max_left _ _,?_⟩
  intro D hD ε
  have hd₀ := (le_max_right _ _).trans hD
  filter_upwards [hf (thermalSpan n) n,hscan (panelPower n),hop,hreport,
    terminal_price_finish h₀ n (ε+U) B₀,frost_aligned_changes q m n (ε+U) hγ h₀,
    ready_depths D 0 zero_lt_one,terminal_thin q,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    switch_ready W φ m B,terminal_probes (W:=W) (φ:=φ) (B:=B) m hL,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))]
    with A hF hscan hop hreport hlim hchg hbase hthin hlog hs hpr hβ
  intro s x h θ D₀ b hx hy hθ hdc l hl hl' t ht ht' k X v a N H hn hr hH hk hE hG p
  have ha := hn.trans hr
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  have htop : t ≤ -β*A := ht.2.trans ((s.grid.logPoint_mono hl').trans_eq hstop)
  have hb : (-A,x,(0:State)) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one _).le,hx⟩
  have hprob := hscan s p' h hb (ht'.trans htop) (terminal_duty hy) b.room
  let F := toMeasurable (Seed.product P : Measure (ℕ → Ω))
    (h.cloud (s.grid.firstFace (-β*A)) n (panelPower n))
  have hm : MeasurableSet F := measurableSet_toMeasurable _ _
  have hF₀ : (Seed.product P : Measure (ℕ → Ω)).real F ≤ Real.exp (-(cloudRate m)*A) := by
    unfold F Measure.real
    rw [measure_toMeasurable]
    exact hprob
  let E := h.safe l ∩ Fᶜ
  have he : MeasurableSet E := (h.safe_meas hl'.le).inter hm.compl
  have hcloud : ∀ z ∈ E, Cloud.CompactPast s.grid (fun r => h.mask r z)
      (s.grid.firstFace (-β*A)) n (panelPower n) A :=
    fun z hz => Classical.byContradiction fun hc => hz.2 (subset_toMeasurable _ _ hc)
  obtain ⟨hs₀,hr₀⟩ := hthin htop
  have hport := hop h hl'.le ht (hs s) hs₀
  obtain ⟨δ,M,κ,l₀,he₁,hf₁⟩ := hF s
  have hP := hU b hn hH (fun {_} hx => (hthin hx).1) hG
  have hb₀ : b.grid.atTime 0 ≤ t - D*Real.log A := by
    have hu := (hbase (A:=A) le_rfl).2.1
    have hg : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos s.pos]
    exact b.grid.first.trans_le (b.grid.fit.first_interval.2.trans (by
      linarith only [ht',hu,hg,hlog]))
  have hleft := (s.grid.onArc hl'.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hleft
  rw [RealAxis.HeatSymbol.time,neg_neg] at hleft
  have hi : ∀ j < l, s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (j+1) → b.Spaced t D n j := by
    intro j hj he
    have hv := panel_log hl' ht hj (D:=(panelPower n:ℝ)) le_rfl he
      ((s.grid.increasing (Nat.succ_le_of_lt hj) hl'.le).trans hleft)
    exact b.grid_spacing hlog hθ (hj.trans hl') hd₀ hb₀ hv.1 (hv.2.trans (le_add_of_nonneg_right zero_le_one))
  have hi' := b.grid_spacing hlog hθ hl' hd₀ hb₀
    ((sub_le_self t (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hlog] : 0 ≤ Real.log A))).trans ht.2)
    (fine_width hl' ht)
  have hint := hchg b hn hr hH hE hP (hs s) hl' ht hport hl hd₀ hi hk hd hdc
    (hpr s) he₁ hf₁ he inter_subset_left hcloud p
  have hterm := hreport b hH hE hP (hs s) hl' ht hs₀ hr₀ hl hi'
    he inter_subset_left hcloud p hint
  have hrate := h.observation_time hl'.le ht
  change RealAxis.HeatSymbol.time (-t) ≤ 1 at hrate
  rw [RealAxis.HeatSymbol.time,neg_neg] at hrate
  have hfinal := hlim hn hr hH (Alarm.Mass.pos t) hrate
  rw [show 4*g*A = β*A/256 by unfold g;ring] at hfinal
  exact (terminal_release m ha hH (h.safe_meas hl'.le) hm hF₀
    (hE.frost_full hl'.le ht (hs s) hβ hport p) hterm).mono hfinal

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}

/-- An observation at the last available grid time just before the long comparison. -/
def FrostOld (k : ℕ) (X : Column) (v : Input) (a N H ε t ξ : ℝ) : Prop :=
  ∃ y ∈ Icc (t-33*Real.log A) (t-32*Real.log A), ∃ r : s.Shot y, ∀ p : Ends,
    Capped ((ν₀).restrict (h₀.safe (s.grid.firstFace y))) 128
      (fun z => Reading.report (h₀.contact r.bound r.arc).positive
        (b.earlierMark k X v a r z) p) (Real.exp (ε*N^((ξ/100000)/2))*H)

def FrostPulseAt (X : Column) (v : Input) (a N H ε ξ : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (rtime k) (rtime (k+1)), t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, b.FrostOld i X v a N H ε t ξ ∧ b.FrostNear i X v a N H t (ξ/512) ∧
      (indices i) ≤ s.grid.firstFace t ∧
      ∀ l ≤ s.grid.firstFace (-β*A), ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
        (p : Ends), 
          Capped ((ν₀).restrict (h₀.safe l)) 8
            (h₀.frostLive hl.le ht v ((b.terminalMotion i X).response l) a p)
            (Real.exp (β*A/128)*H/(radiusTime t)^3)

variable {b} {ξ : ℝ}

/-- The two comparison radii are rounded independently. The older Gaussian
direction is charged once against the observations between them. -/
theorem frost_grid
    (hprice : ∀ j ≤ endIndex, b.observedDepth j X (s.flat_shot b.grid j) ≤ Real.sqrt (N^(ξ/512))*H)
    (_hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) (heu : 0 ≤ ε) (hNA : N ≤ A)
    (hqθ : θ ≤ ξ/100000) (hlog : 1000000 ≤ ξ*Real.log A)
    (hθ : θ ≤ 1/5000000000) (hd : 33 ≤ d) (hg : 10000000000 ≤ Real.log A) (hl : (d+1)*Real.log A ≤ A/2)
    (hH : 0 ≤ H) (hv : forward (r₀) x.2.1 X = v)
    (hn : 1 ≤ N) (hmv : b.FrostRoll X v N H ε d ξ)
    (h₈ : let a := Shot.factor A (r₀) x.2.1 X
          ∀ {i : ℕ} {t : ℝ}, t ∈ Ico (-A/100) (-β*A) →
          (i = 0 ∨ (level) i ≤ s.grid.firstFace (t-d*Real.log A)) →
          b.GridReadings i X v a N H ε t d →
          ∀ {l : ℕ}, l ≤ s.grid.firstFace (-β*A) → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends),
            
            Capped ((ν₀).restrict (h₀.safe l)) 8
              (h₀.frostLive hl.le ht v ((b.terminalMotion i X).response l) a p)
              (Real.exp (β*A/256)*H/(radiusTime t)^3)) :
    b.FrostPulseAt X v (Shot.factor A (r₀) x.2.1 X) N H ε ξ := by
  intro k hk t ht ht'
  let u := t-d*Real.log A
  have ha : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos s.pos]
  have hu : u ∈ Icc (firstTime A θ) (b.grid.atTime k) := by
    obtain ⟨_,hu'⟩ := b.grid.part.widths k hk
    have hh : b.grid.atTime (k+1) - b.grid.atTime k ≤ θ*Real.log A+1 := by
      rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show k+1 ≤ endIndex from hk),
        min_eq_left hk.le]
      exact hu'
    constructor
    · exact b.grid.fit.first_interval.2.trans (by
        unfold u
        linarith only [ht'.1,hl,ha,hg])
    · unfold u
      linarith only [hh,ht.2,hg,
        mul_le_mul_of_nonneg_right (show θ ≤ d-1 by linarith only [hθ,hd])
          (show 0 ≤ Real.log A by linarith only [hg])]
  let i := b.cutIndex u k
  have hi : i ≤ k := b.cutIndex_le u k
  obtain ⟨h₁,h₂⟩ := b.cutIndex_bounds hk hu
  have h₃ : t ≤ b.grid.atTime i + (d+1)*Real.log A := by
    change u - _ ≤ b.grid.atTime i at h₁
    unfold u at h₁
    linarith only [hg,h₁,mul_le_mul_of_nonneg_right hθ
      (show 0 ≤ Real.log A by linarith only [hg])]
  have hm : b.grid.atTime i ≤ t-d*Real.log A := h₂
  have hi₀ : (level) i ≤ s.grid.firstFace (t-d*Real.log A) := by
    have hshot := s.flat_shot b.grid i
    have hv : s.grid.logPoint 0 ≤ u :=
      (s.grid.logPoint_mono (Nat.zero_le _)).trans (hshot.arc.1.trans h₂)
    have hw : u ≤ s.grid.logPoint s.grid.k :=
      hu.2.trans ((b.grid.interval k).2.trans_eq (final_radius (s.sample 0)).symm)
    exact s.grid.first_le (h₂.trans (s.grid.first_spec hv hw).2.2)
  have hg₀ : 0 ≤ Real.log A := by linarith only [hg]
  have hD : 4 ≤ d*Real.log A := by
    linarith only [hg,mul_le_mul_of_nonneg_right hd hg₀]
  have hu₁ : b.grid.atTime i ≤ t-4 := by linarith only [hm,hD]
  let r := b.cutIndex (t-4) k
  obtain ⟨hir,hrk,hr⟩ := b.cutIndex_between (i:=i) (y:=t-4) hk
    ⟨hu₁,(sub_le_self t (by norm_num : (0:ℝ) ≤ 4)).trans ht.2⟩ hi
  let y := t-32*Real.log A
  let j := b.cutIndex y k
  obtain ⟨hij,hjk,hj⟩ := b.cutIndex_between (i:=i) (y:=y) hk
    ⟨hm.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show 32 ≤ d by linarith only [hd]) hg₀) _),
      (sub_le_self _ (by positivity)).trans ht.2⟩ hi
  have hh (n : ℕ) (hn' : n ≤ k) :
      b.grid.atTime (n+1)-b.grid.atTime n ≤ θ*Real.log A+1 := by
    have hu' := (b.grid.part.widths n (hn'.trans_lt hk)).2
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left
      (Nat.succ_le_of_lt (hn'.trans_lt hk)),min_eq_left (hn'.trans hk.le)]
    exact hu'
  have gap := mul_le_mul_of_nonneg_right hθ hg₀
  have hna : Real.sqrt (N^(ξ/512)) ≤ A := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (zero_le_one.trans hn)]
    exact (Real.rpow_le_self_of_one_le hn (by linarith only [hu₀])).trans hNA
  have hits {u : ℕ} (hu' : u ≤ endIndex) : ∀ j ∈ Ico i u,
      b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H :=
    fun j hj => (hprice j (hj.2.le.trans hu')).trans (mul_le_mul_of_nonneg_right hna hH)
  have read (u : ℕ) (hu' : u ≤ endIndex) (hu₀ : i ≤ u)
      (hu₁ : b.grid.atTime u ≤ t) :
      b.observedDepth i X (s.flat_shot b.grid u) ≤ Real.exp (ε*N^((ξ/100000)/2))/2*H :=
    (hmv.read hu₀ hu' (hits hu') (hu₁.trans_lt ht'.2) (hu₁.trans h₃)
      (s.flat_shot b.grid u)).1 ((hprice u hu').trans (mul_le_mul_of_nonneg_right hna hH))
  have past : b.GridReadings i X v (Shot.factor A (r₀) x.2.1 X) N H ε t d := by
    intro n hn' hy
    apply (b.observedDepth_iff i X (s.flat_shot b.grid n) hv (by positivity)).mp
    have he : Real.exp (ε*N^((ξ/100000)/2))/2 ≤ Real.exp (ε*N^((η₁)/2)) := by
      refine (half_le_self (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by linarith only [hu₀])) heu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hH)
    rcases le_total i n with h|h
    · exact read n hn' h hy.2
    have he := (b.grid.ordered h).antisymm (hm.trans hy.1)
    have aux {z : ℝ} (f : s.Shot z) (hz : z = b.grid.atTime i) :
        b.observedDepth i X f = b.observedDepth i X (s.flat_shot b.grid i) := by
      subst z
      rfl
    rw [aux _ he]
    exact read i (hi.trans hk.le) le_rfl (he.ge.trans hy.2)
  have hr₀ := hrk.trans hk.le
  have hj₀ := hjk.trans hk.le
  have hy : y ≤ t := sub_le_self _ (by positivity)
  have hyt : b.grid.atTime j ≤ t := hj.1.trans hy
  refine ⟨r,hrk,?_,?_,?_,?_⟩
  · have hh' : t-33*Real.log A ≤ b.grid.atTime j := by
      have hy' : t-32*Real.log A ≤ b.grid.atTime (j+1) := hj.2
      linarith only [hy',hh j hjk,gap,hg]
    exact ⟨_,⟨hh',hj.1⟩,s.flat_shot b.grid j,
      (b.observedDepth_iff r X (s.flat_shot b.grid j) hv (Y:=Real.exp (ε*N^((ξ/100000)/2))*H) (by positivity)).mp
        ((hmv.read hir hr₀ (hits hr₀) (hyt.trans_lt ht'.2)
          (hyt.trans h₃) (s.flat_shot b.grid j)).2 (read j hj₀ hij hyt))⟩
  · have hh' : t-b.grid.atTime r ≤ ξ/512/80*Real.log A := by
      linarith only [hr.2,hh r hrk,mul_le_mul_of_nonneg_right hqθ hg₀,hlog]
    refine ⟨_,hr.1,hh',s.flat_shot b.grid r,
      (b.observedDepth_iff r X (s.flat_shot b.grid r) hv (Y:=Real.sqrt (N^(ξ/512))*H) (by positivity)).mp ?_⟩
    exact hprice r hr₀
  · have hshot := s.flat_shot b.grid r
    have hu : b.grid.atTime r ≤ t := hr.1.trans (sub_le_self _ (by norm_num))
    have hg' := (s.grid.logPoint_mono (Nat.zero_le _)).trans (hshot.arc.1.trans hu)
    have htop : t ≤ s.grid.logPoint s.grid.k := ht'.2.le.trans_eq (final_radius (s.sample 0)).symm
    exact s.grid.first_le (hu.trans (s.grid.first_spec hg' htop).2.2)
  intro l hb hl' ht'' p
  exact hmv.live hir hr₀ (hits hr₀) ht'.2 h₃ hl' ht'' p
    (h₈ ht' (Or.inr hi₀) past hb hl' ht'' p)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostCollectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}

local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm

open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even


/-- For nonzero directions, the fine control at the terminal radii pays for both earlier comparison times. -/
theorem SensorSetup.frost_collect {u : ℝ} (h : SensorSetup W φ m B K u)
    (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    θ ≤ ξ/100000 →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      e ≠ 0 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {D₀ : ℝ} (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A →
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 Y
      (∀ i ≤ p.grid.part.count, p.observedDepth i Y (s.flat_shot p.grid i) ≤ N^(ξ/1024)*σ/2) →
      p.FrostPulseAt Y (0,e,0) a N σ 1 ξ ∧
        ∀ i, p.EarlierSize i Y (0,e,0) a σ (2*historyExponent m+60) := by
  have hc₀ : Alarm.OffBall.Clipping W φ (cloudRate m+10) B := by
    obtain ⟨T,ht⟩ := h.deep
    refine ⟨max T 0, fun i hT hi => ?_⟩
    refine (ht i ((le_max_left _ _).trans hT) hi).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ ((le_max_right _ _).trans hT)
    unfold cloudRate
    linarith only [crudePrice_history m,historyExponent_nonneg m]
  have h₈ := FlatBoard.frost_grid_eighth W φ m hB family hc₀ hT hh hδ hβ hg hwidth h.localized hd
  filter_upwards [h₈,h.frost_roll hsc hB family hnorm hT hh hδ hβ hg hd hξ
    (by linarith only [hu₀])] with R he hm
  filter_upwards [he,hm,eventually_ge_atTop (0:ℝ)] with J he hm hJ
  obtain ⟨d₂,_,he⟩ := he
  let d₁ := ⌈max d₂ 33⌉₊
  have hd₁ : d₂ ≤ (d₁:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hd₃ : 33 ≤ (d₁:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  intro θ M hθ hθ' hθ''
  have hε : 0 < (1:ℝ) := zero_lt_one
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 ((he (D:=d₁) hd₁ 1).and
    (FlatBoard.terminal_size W φ m B hnorm (by linarith only [hh])))
  filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop hξ).eventually
      (eventually_ge_atTop 1000000), FlatBoard.ready_depths d₁ 0 hε,
    hm d₁ hε,(Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10000000000),
    eventually_ge_atTop A₀,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hn hready hbill hθA hlarge hA hN h₂
  intro A σ x s d hsig hline hP hg hq b r v L hσ hm hL hl e hne hrun D₀ p hD₀ Y a hprice
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨h₁,h₃⟩ := h₀' A (hA.trans d.fit.low)
  obtain ⟨_,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 Y = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 Y‖ ≤ _ at hv
  rw [hfwd] at hv
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hsz := h₃ p hσ.le hs₀
    hv (X:=Y) (ha hne)
  obtain ⟨_,hbig,_⟩ := hready d.fit.low
  have hqA : x.2.1^2 * A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  have heθ : 1 ≤ θ*Real.log A := hθA.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith only [hN]) d.fit.low) hθ.le)
  have hvY : ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 Y‖ ≤ Real.exp (7*A)*σ :=
    by rw [hfwd]; exact hv
  have hmv := hbill d.fit.low d.fit.high p hP hqA hrun heθ hD₀
    hσ.le hvY (ha hne) hfwd
  have hlog := hlarge.trans (Real.log_le_log (zero_lt_one.trans d.fit.positive) d.fit.low)
  have hsqrt : N^(ξ/1024) = Real.sqrt (N^(ξ/512)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (zero_le_one.trans d.fit.positive.le)]
    congr 1
    ring
  have hn' := hn.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans d.fit.positive) d.fit.low) hξ.le)
  refine ⟨FlatBoard.frost_grid (b:=p) (X:=Y) ?_ hξ hu₀ hε.le d.fit.low hθ'' hn' hθ'
    hd₃ hlog hbig hσ.le hfwd d.fit.positive.le hmv ?_,hsz⟩
  · intro j hj
    rw [← hsqrt]
    exact (hprice j hj).trans (half_le_self (by have := zero_lt_one.trans d.fit.positive; positivity))
  intro a' i t ht hi h₅ l h₆ hl ht' pt
  exact h₁ p hs hrun hθ' (SensorLine.common d hline hsig) h₆ hl ht' ht.1
    d.fit.positive.le d.fit.low hσ.le hi (hsz i) h₅ pt


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}

open Tangent.Even.Pieces

def FrostSafe (k : ℕ) (X : Column) (v : Input) (a N H ξ ρ D : ℝ)
    (r : s.Shot t) : Prop :=
  let l := s.grid.firstFace t
  let S := h₀.safe l
  let Y := Real.exp (N^((ξ/100000)/2))*H
  ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
    let V := h₀.frostLive r.bound r.arc v ((b.terminalMotion k X).response l) a p
    Capped ((ν₀).restrict S) 4 V (N^(ξ/512)*H/(radiusTime t)^3/4) ∧
    ∀ R ∈ Icc (Real.exp t) (D*A*Real.exp t),
      let C := frostBand A Y ρ R t
      (R/240 ≤ dist p.1 p.2 → Capped ((ν₀).restrict S) 4 V (C+C)) ∧
      (80*(A^(θ/2:ℝ))*Real.exp t ≤ R →
        Capped ((twins W (testing R p.1)).restrict (S ×ˢ S)) 4 (fun z => V z.1 - V z.2)
          (2*C + 2*C))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_interval (ht : t ∈ Ico (-A/100) (-β*A)) :
    ∃ k < endIndex, t ∈ Icc (rtime k) (rtime (k+1)) := by
  classical
  have ha := s.pos
  have ht₀ : b.grid.atTime 0 ≤ t :=
    b.grid.first.trans_le (b.grid.fit.first_interval.2.trans
      (by linarith only [ht.1,ha,Real.log_nonneg (show 1 ≤ A by linarith only [s.large]),
        Real.log_le_sub_one_of_pos ha]))
  have hex : ∃ i : ℕ, t < b.grid.atTime i :=
    ⟨endIndex,ht.2.trans_eq b.grid.last.symm⟩
  let i := Nat.find hex
  have h₀' : t < b.grid.atTime i := Nat.find_spec hex
  have hi : 0 < i := Nat.pos_of_ne_zero (fun he => (not_lt.mpr ht₀) (he ▸ h₀'))
  have hu : i ≤ endIndex := Nat.find_min' hex (ht.2.trans_eq b.grid.last.symm)
  refine ⟨i-1,by omega,not_lt.mp (Nat.find_min hex (show i-1 < i by omega)),?_⟩
  rw [Nat.sub_add_cancel hi]
  exact h₀'.le

variable {ξ : ℝ}

theorem frost_chosen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hd : DecisionJets W φ m B)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (a₀ : FrostLensCharges q) (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ D : ℝ, ∀ᶠ N in atTop,
    ∀ {A H ρ : ℝ} {x : State} {s : Gauge W φ m B A}
      {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      N ≤ A → A ≤ 2*N → 0 < H → 0 ≤ ρ → ρ ≤ a₀.κ/3000 → ρ*D ≤ β/128 →
      ∀ {X : Column} {v : Input} {a : ℝ}, b.FrostPulseAt X v a N H 1 ξ →
      (∀ i, b.EarlierSize i X v a H (2*historyExponent m+60)) →
      ∀ {t : ℝ} (r : s.Shot t), t ∈ Ico (-A/100) (-β*A) →
      ∃ i ≤ b.grid.part.count,
        s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace t ∧
        b.FrostSafe i X v a N H ξ ρ D r := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) family hh hB hδ hβ hT)
  filter_upwards [hh₀] with R hr
  filter_upwards [hr] with J hj
  intro θ hθ D
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (hj.and (frost_bands W φ m B hd a₀ hθ (2*historyExponent m+60) D))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    frost_small (ξ:=ξ/512) (by positivity) (by linarith only [hu₀]) W φ m B hd a₀
      (2*historyExponent m+60) D]
    with N hn hn' hq
  intro A H ρ x s h D₀ b hs hx hy hA hA' hH hρ hκ hb X v a hp hsz t r ht
  obtain ⟨hact,hfar⟩ := h₀' A (hn.trans hA)
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have he₁ := s.grid.first_spec he₀ hstop.ge
  have u : s.Shot (-β*A) := ⟨he₁.1,he₁.2⟩
  specialize hact s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at hact
  have h₀'' : h.Activation (s.grid.firstFace (-β*A)) (Real.exp (-β*A)) :=
    hact s le_rfl rfl hx u le_rfl hy
  have hli := s.grid.first_le (ht.2.le.trans u.arc.2)
  have hl : s.grid.firstFace t < s.grid.k := by
    by_contra! hle
    exact (not_le.mpr ht.2) (hstop.ge.trans ((s.grid.logPoint_mono hle).trans r.arc.1))
  have hact' : h.Activation (s.grid.firstFace t) (Real.exp (-β*A)) :=
    fun j hj => h₀'' j (hj.trans_le hli)
  obtain ⟨k,hk,hkt⟩ := b.frost_interval ht
  obtain ⟨i,hi,⟨y,hyp,u₀,hrow⟩,ho,hki,h₈⟩ := hp k hk t hkt ht
  have hsize := hsz i
  refine ⟨i,hi.trans hk.le,hki,?_⟩
  unfold FrostSafe
  intro l S Y p hp' V
  have hrow' := h₈ l hli hl r.arc p
  refine ⟨hq b hs hA hA' hH hsize hl r.arc ht hact' ho p hp' hrow',?_⟩
  intro R hz
  have hY : H ≤ Y := le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (by positivity))
  rw [one_mul] at hrow
  exact hfar b hs (neg_neg A).ge hH hY hρ hκ hb hsize hl r.arc ht hki hact'
    hyp u₀ ⟨b.earlier_measured i X v a u₀,hH.le.trans hY,hrow⟩ p hp' R hz hrow'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
