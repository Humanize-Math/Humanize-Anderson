import Critical.TransitArcScalarCoeff
import Critical.TransitArcPrefixTrial
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarSeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 490000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time


local notation "f₀" => physicalLine j p z c k i
local notation "α₀" => kinetic ((f₀) r)
local notation "g₀" => Prod.fst (Prod.snd ((f₀) r))
local notation "L₀" => normalizedDirection N j p z k
local notation "W₀" => Meter.arcWeight N j p z k
local notation "σ₀" => (W₀)/N

theorem exact_first_clock
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hb : β ≤ 1)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 0 < N) (hw : 0 < W₀)
    (hs : HasDerivAt (fun t => ((f₀) t).2.1) l r)
    (hx : N*(g₀)^2 ∈ Icc (2:ℝ) 64) (ha : ‖α₀‖ ≤ Meter.radius) :
    Meter.scalarClock N (α₀) (L₀) ((g₀)^2) (2*(g₀)*l/(σ₀)) * (W₀) =
      (arcMove N j p z k).1 := by
  let v₀ := 2*(g₀)*l/(σ₀)
  let a := (α₀)
  let b₀ := (g₀)^2
  have hσ : 0 < (σ₀) := div_pos hw hn
  have hg : 0 < b₀ := pos_of_mul_pos_right
    ((by norm_num : (0:ℝ) < 2).trans_le hx.1) hn.le
  have hbox : (N*b₀,a) ∈ Meter.box 65 :=
    first_box (by norm_num) hx (by rw [sub_self,abs_zero]; norm_num) ha
  have hl : HasDerivAt (fun t => N*((f₀) t).2.1^2) ((σ₀)*(N*v₀)) r := by
    have hu : (σ₀)*(N*v₀) = N*(2*(g₀)*l) := by
      unfold v₀
      field_simp
      ring
    rw [hu]
    simpa only [Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one] using (hs.pow 2).const_mul N
  have hd : HasDerivAt (Meter.bare N j p z k i) ((σ₀) • (N*v₀,(L₀))) r :=
    hl.prodMk (trajectory_deriv hn hw i r)
  have he := Meter.bare_response hn (by norm_num : (0:ℝ) < 65) e w hb hi hr hbox
  rw [hd.deriv] at he
  change N • Meter.tangent (N*b₀,a) ((σ₀) • (N*v₀,(L₀))) = arcMove N j p z k at he
  rw [map_smul,smul_comm N (σ₀),Meter.ideal_response (by norm_num : (0:ℝ) < 65) hn hg hbox] at he
  rw [← he,Prod.smul_fst,smul_eq_mul]
  change variation (Meter.leading a) (Meter.leadingMark a (L₀)) b₀ v₀/N * (W₀) = _
  unfold a b₀ v₀
  ring

end Gauge
end Critical.Shield.Method.Vary
