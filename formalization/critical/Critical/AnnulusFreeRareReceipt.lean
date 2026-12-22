import Critical.AnnulusFreeRarePatches
import Critical.AnnulusFreeRareSmall
import Critical.AnnulusFreeRareMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareReceiptFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareReceiptSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareReceiptBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N

def TightReports (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
          let S := (h₀).safe (level s N θ j)
          ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ((Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)) 2 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p)
              (N^(-64:ℝ)*H)


def gapSource (hj : j < endIndex) (X : TangentV) (v : View (ord) N θ)
    (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :=
  Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z - v.raw t (d.rowDirection hj.le X z) i

structure GapTest (hj : j < endIndex) (X : TangentV) (v : View (ord) N θ)
    (t : UnitTorus) (H : ℝ) : Prop where
  background : DistantRows (OffBall.regions W) t (fun i z => v.raw t (d.rowBackground hj.le z) i)
    N (N^2) (Real.exp (-14*A))
  missing : ∀ i, Bound ν₀ 2 (fun z => d.centeredMeasurement hj X t i z -
    v.raw t (d.rowDirection hj.le X z) i) (N^(-61:ℝ)*H)
  window : ∀ (h : ∀ s, (OffBall.regions W).info s ≤ (inferInstance : MeasurableSpace (ℕ → Ω))) (i j : C₁),
    N^12 < FreeSum.separation t i j →
    Bound (refreshed (OffBall.regions W) (tile t i) (tile t j) h) 2
      (fun z => d.gapSource hj X v t i z.1 - d.gapSource hj X v t i z.2)
      (Real.exp (-14*A)*H)

theorem tight_saved (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hq : Shortage N θ M) (hM : 1 ≤ M) (hh : 0 ≤ H)
    (hw : cellPrice N M ≤ N) (hs : d.TightReports hj X H) :
    d.TightPair hj X t i (N^(-63:ℝ)*H) := by
  have hp := zero_lt_one.trans_le hq.large
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · exact d.idle_tight hj X t i hx (by positivity)
  have hc : cellPrice N M * (N^(-64:ℝ)*H) ≤ N^(-63:ℝ)*H := by
    refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ N^(-64:ℝ)*H)) ?_
    rw [←mul_assoc,show (-63:ℝ) = 1+(-64:ℝ) by norm_num,Real.rpow_add hp,Real.rpow_one]
  have he := d.tight_average hj X t i (by positivity : 0 ≤ N^(-64:ℝ)*H)
    (one_le_mul_of_one_le_of_one_le hM hq.scale) (hs hx t i)
  exact Capped.mono he hc

theorem gap_budget (hj : j < endIndex) (t : UnitTorus) {v : View (ord) N θ} [NeZero (ord)]
    (hb : d.RowBudget) (hm : d.Retention) (hs : d.SafeCost)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hq : Shortage N θ M)
    (ht : θ ≤ 1/100000000) (hlarge : 4*N^260 ≤ Real.exp N)
    (hp : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hM : 1 ≤ M) (hg : 1 ≤ g*(2*N))
    (hscale : RareVolume N) (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hnear : d.TightReports hj X H) (hD : (load₀).D j X ≤ H)
    (hclip : ∀ i, d.tight_test hj X t i)
    (hgap : d.GapTest hj X v t H) :
    TwinBudget (OffBall.regions W) t (d.gapSource hj X v t)
      (fun i z => v.raw t (d.rowBackground hj.le z) i) ((g*H/N^6)/4) := by
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hN := zero_lt_one.trans_le hq.large
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=allowance N θ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  refine rare_budget hn d.fit.low hlarge hscale hord hH hg ⟨?_,hgap.window⟩ hgap.background
  intro i
  have h₁ := d.near_projection hj t i hb hm hs hh hf hn hq ht hlarge hp
    (d.tight_saved hj t i hq hM hH hsmall hnear) (hclip i) hD
  have h₂ := (hgap.missing i).sub h₁ (by decide)
  have he : N^(-61:ℝ)*H + N^(-62:ℝ)*H ≤ N^(-60:ℝ)*H := by
    have hu := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-62:ℝ) ≤ -61)) hH
    rw [show (-60:ℝ) = 1+(-61:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
    have h₁' : 0 ≤ N^(-61:ℝ)*H := by positivity
    linarith only [hu,h₁',mul_le_mul_of_nonneg_right hn h₁']
  simpa only [gapSource,sub_sub_sub_cancel_left] using h₂.mono he

end Board
end Gauge
end Critical.Shield.Method.Vary
