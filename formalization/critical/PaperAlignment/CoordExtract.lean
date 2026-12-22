import PaperAlignment.SecantRawEstimate
import PaperAlignment.SecantDepth

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance coordExtractFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}

variable {hb : β ≤ 1/100000000} {K₀ : ℝ}
open Meter.Trace.Growth


def CoordStability (v : Gauge W φ m B L) (N : ℝ) (b p z : State) (c : ℝ → ℝ)
    (k i n : ℕ) (r E : ℝ) : Prop :=
  ∃ (Y : ℝ) (G : Coordinates.Kinetic),
    HasDerivAt (fun t => v.frozenClock N (facePoint L (secantPath p z c k i t)) b) Y r ∧
    HasDerivAt (fun t => entries (v.frozenMatrix N (facePoint L (secantPath p z c k i t)) b)) G r ∧
    ‖G - GridLine.part k • (kinetic z-kinetic p)‖ +
      (n:ℝ)⁻¹*|Y - GridLine.part k*(clock z-clock p)| ≤ E*secantNorm n p z k

theorem coord_extract {n : ℕ} {u : Fast} {E : ℝ} (hn : 2 ≤ N)
    (hl : N ≤ L) (ht : L ≤ 2*N) (hl' : L ∈ Icc (n:ℝ) (n+1)) (hE : 0 ≤ E)
    (hd : HasDerivAt (v.lineRead N b p z c k i) u r)
    (hu : ‖u - secantMove N p z k‖ ≤ E*arcSize N p z k) :
    v.CoordStability N b p z c k i n r (6*E) := by
  have hp : 0 < N := by linarith only [hn]
  have h₀ : (0:ℝ) < n := by linarith only [hl,hl'.2,hn]
  let F := ContinuousLinearMap.fst ℝ ℝ Coordinates.Kinetic
  let G := ContinuousLinearMap.snd ℝ ℝ Coordinates.Kinetic
  refine ⟨u.1,N⁻¹ • u.2,F.hasFDerivAt.comp_hasDerivAt r hd,?_,?_⟩
  · have hh : HasDerivAt (fun t => N⁻¹ • (N • entries
        (v.frozenMatrix N (facePoint L (secantPath p z c k i t)) b))) (N⁻¹ • u.2) r :=
      (G.hasFDerivAt.comp_hasDerivAt r hd).const_smul N⁻¹
    simpa only [inv_smul_smul₀ hp.ne'] using hh
  have h₁ : |u.1 - GridLine.part k*(clock z-clock p)| ≤ E*arcSize N p z k := by
    rw [←Real.norm_eq_abs]
    exact (norm_fst_le (u - secantMove N p z k)).trans hu
  have h₂ : ‖u.2 - GridLine.part k • (N • (kinetic z-kinetic p))‖ ≤ E*arcSize N p z k :=
    (norm_snd_le (u - secantMove N p z k)).trans hu
  let X := E*arcSize N p z k
  have hX : 0 ≤ X := (norm_nonneg _).trans hu
  have hG : ‖N⁻¹ • u.2 - GridLine.part k • (kinetic z-kinetic p)‖ ≤ X/N := by
    rw [smul_comm (GridLine.part k) N] at h₂
    have hh := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hp.le)
    rw [←abs_of_pos (inv_pos.mpr hp),←Real.norm_eq_abs,←norm_smul,smul_sub,
      inv_smul_smul₀ hp.ne',Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at hh
    exact hh.trans_eq (by unfold X; ring)
  have hy : (n:ℝ)⁻¹*|u.1 - GridLine.part k*(clock z-clock p)| ≤ 2*(X/N) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
    change (n:ℝ)⁻¹*X ≤ _
    rw [←div_eq_inv_mul,←mul_div_assoc,div_le_div_iff₀ h₀ hp]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hl,hl'.2,hn] : N ≤ 2*(n:ℝ)) hX).trans_eq
      (by ring)
  have hsize : secantNorm L p z k ≤ secantNorm n p z k :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) h₀ hl'.1)
  have hx : X/N ≤ E*(2*secantNorm n p z k) := by
    unfold X
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((secantNorm_compare hp hl ht p z k).2.trans
      (mul_le_mul_of_nonneg_left hsize (by norm_num))) hE
  linarith only [hx,hG,hy]

end Gauge
end Critical.Shield.Method.Vary
