import Critical.TransitBoardSpeed
import Critical.TransitArcCellNatural
import Critical.TransitArcMeanPhysicalBalance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

namespace FlatBoard

theorem small_radius {θ : ℝ} (p : Fit A A θ) :
    (Real.exp (-A))^2 * A^(1/50:ℝ) ≤ 4*(Tangent.Radii.radius A A θ 0)^2 := by
  have ha := zero_lt_one.trans p.positive
  have h₀ := (p.brackets (Nat.zero_le _)).1
  rw [p.time_zero,Real.exp_add] at h₀
  have hr := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [div_pow,mul_pow,← Real.exp_nat_mul (Real.log A/100) 2] at hr
  have hh : Real.exp ((2:ℕ)*(Real.log A/100)) = A^(1/50:ℝ) := by
    rw [Real.rpow_def_of_pos ha]
    push_cast
    congr 1
    ring
  rw [hh] at hr
  linarith only [hr]

theorem fixed_mass_speed {θ σ : ℝ} (p : Fit A A θ)
    (hs : 0 < σ) {z : ℝ}
    (ht : |z| * (Tangent.Radii.radius A A θ 0)^2 ≤ H) (hJ : 4*H < J*σ) :
    |σ⁻¹*z*(Real.exp (-A))^2| < J/A^(1/50:ℝ) := by
  have ha := zero_lt_one.trans p.positive
  rw [abs_mul,abs_mul,abs_inv,abs_of_pos hs,abs_of_nonneg (sq_nonneg (Real.exp (-A))),
    lt_div_iff₀ (by positivity : 0 < A^(1/50:ℝ)),mul_assoc,mul_assoc,inv_mul_lt_iff₀ hs]
  refine lt_of_le_of_lt ?_ (hJ.trans_eq (mul_comm J σ))
  have hk := mul_le_mul_of_nonneg_left (small_radius p) (abs_nonneg z)
  linarith only [ht,hk]

theorem fixed_parameter_speed {g l U σ : ℝ} (ha : 0 < A) (hs : 0 < σ)
    (hg : 1 ≤ g * Real.sqrt A) (hu : U ≤ σ)
    (hl : |2*g*l| ≤ 1600*U/A) :
    |σ⁻¹*l| ≤ 800/Real.sqrt A := by
  have hp := Real.sqrt_pos.mpr ha
  have hg₀ := pos_of_mul_pos_left (zero_lt_one.trans_le hg) hp.le
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*g),le_div_iff₀ ha] at hl
  rw [abs_mul,abs_inv,abs_of_pos hs,le_div_iff₀ hp,mul_assoc,inv_mul_le_iff₀ hs]
  have h₀ := mul_le_mul_of_nonneg_right hg (mul_nonneg (abs_nonneg l) hp.le)
  rw [one_mul,mul_mul_mul_comm g _ _ _,Real.mul_self_sqrt ha.le] at h₀
  linarith only [h₀,hl,hu]

/-- A signed fixed-cutoff column fits the same normalization as an arc
direction. A straight line is enough since only its velocity is used. -/
theorem recorded_arc {θ S σ : ℝ} {b : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S}
    {r : Regime C (A₀) θ} {hg : 0 < (w₀).2.1.2.1}
    {hq : (w₀).2.1.2.1^2 * (A₀) ≤ 64}
    (hdata : b.RecordedData r hg hq L)
    (e : Ends (β/2) D₀ (j+1) w y) (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : 0 < σ) (hu : (cost₀) ≤ σ)
    (hJ : let D := b.tape r hg hq
          let Y := fixedColumn D.start (w₀).2.1.2.1 (v₀)
          4*b.recordedHeight r hg hq Y (1601*(L*(cost₀))) < J*σ) :
    ∃ (p : ℝ → State) (l : ℝ) (Z : Coordinates.Kinetic),
      p 0 = levelState j w y f t ∧ ‖Z‖ ≤ 1 ∧
      cellMassSpeed (A₀) (A₀) J σ p 0 ∧ |σ⁻¹*l| ≤ 800/Real.sqrt (A₀) ∧
      arcDirection p 0 l (σ • Z) = -(v₀) := by
  let x := levelState j w y f t
  let v := -(v₀)
  let p := fun u : ℝ => (x.1 + u*v.1,x.2)
  have he : deriv (fun u => (p u).1) 0 = v.1 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add x.1).deriv
  obtain ⟨hg',_,hkin,h₀,_⟩ := hdata
  refine ⟨p,v.2.1,σ⁻¹ • v.2.2,?_,?_,?_,?_,?_⟩
  · simp [p,x]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs,mul_one]
    change ‖-(v₀).2.2‖ ≤ σ
    rw [norm_neg]
    exact hkin.trans hu
  · rw [cellMassSpeed,he]
    change |σ⁻¹*(-(v₀).1)*(Real.exp (-(A₀)))^2| < _
    exact fixed_mass_speed b.grid.fit hs (by rw [abs_neg]; exact h₀) hJ
  · change |σ⁻¹*(-(v₀).2.1)| ≤ _
    rw [mul_neg,abs_neg]
    exact fixed_parameter_speed (scale_pos _) hs hg' hu
      (fixed_coupling (f:=f) e d (by linarith only [q.short]) hm ht)
  · rw [arcDirection,he,smul_inv_smul₀ hs.ne']

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
