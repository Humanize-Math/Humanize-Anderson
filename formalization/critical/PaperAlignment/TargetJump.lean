import PaperAlignment.TargetTerminal
import PaperAlignment.SecantRawJump

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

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
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {ρ₀ : ℝ}

theorem target_velocity_cost {g a : ℝ} (hn : 0 < N) (ht : 0 < t)
    (hu : |ρ₀| < R) (hR : 4800*R ≤ Real.sqrt N)
    (hg : 0 < g) (hg' : ‖g‖ ≤ 1) (hs : 2*t ≤ σ)
    (hl : |t⁻¹*a| ≤ 800/Real.sqrt N) :
    |2*g*a*ρ₀| ≤ σ/6 := by
  rw [Real.norm_of_nonneg hg.le] at hg'
  rw [abs_mul,abs_inv,abs_of_pos ht,le_div_iff₀ (Real.sqrt_pos.mpr hn),mul_assoc,inv_mul_le_iff₀ ht] at hl
  have ha := mul_le_mul_of_nonneg_left hR (abs_nonneg a)
  have hc : |a| * |ρ₀| ≤ t/6 := by
    linarith only [ha,hl,mul_le_mul_of_nonneg_left hu.le (abs_nonneg a)]
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc _ |a|]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hg' ht.le,hs])

theorem TargetTrack.raw_jump_control (h : v.TargetTrack J R T ρ₀ p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (line₀) e r)
    (fr : v.FreeLevel ((line₀) r))
    (b₀ : v.Large X L) (hβ : β ≤ 1/100) (hs : radiusTime (-β*L) ≤ β)
    (hσ : 0 ≤ σ) (hcost : 48*(1024/β^2)*‖e.2.2‖ ≤ σ)
    (hv : ‖((0,e,0):Input)‖ ≤ Real.exp (4*L)*H)
    (hH : H ≤ L*σ) (he : 12*L ≤ Real.exp (5*L)) (ha : 64 ≤ L)
    (ht : 0 < t) (hu : |ρ₀| < R) (hR : 4800*R ≤ Real.sqrt N)
    (hσt : 2*t ≤ σ) (hl : |t⁻¹*e.2.1| ≤ 800/Real.sqrt N) (hn' : 0 < N)
    (hj : RawJumpAt W φ m B J R θ S L)
    {g : v.Room (secantInput L (secantPath p z c k i) r)} (p₀ : FlatBoard g θ S)
    (hgood : p₀.good = g.safe (v.grid.firstFace (-β*L))) (hend : p₀.MeasuredEnd)
    (hD : let Y := fixedColumn (Tangent.Radii.radius L L θ 0) ((line₀) r).2.1 e
          ∀ j ≤ p₀.grid.part.count, p₀.terminalRows.D j Y ≤ H) :
    v.TerminalControl ((line₀) r) (-e) σ := by
  by_cases hn : e = 0
  · rw [hn,neg_zero]
    intro h hw p
    rw [show ((0:ℝ),(0:State),(0:State)) = (0:Input) by rfl,map_zero,mul_zero,abs_zero]
    exact hσ
  have hh : 0 < H := by
    have hz : ((0,e,0):Input) ≠ 0 := fun h => hn (congrArg (fun z : Input => z.2.1) h)
    exact pos_of_mul_pos_right ((norm_pos_iff.mpr hz).trans_le hv) (Real.exp_pos _).le
  have hσ' := pos_of_mul_pos_right (hh.trans_le hH) v.pos.le
  have hx : Trajectory.Body.Safe β J L ((line₀) r) :=
    (h.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))).2.1
  obtain ⟨hg,hq⟩ := Plate.coupling (plate_at_base hx) v.pos le_rfl
  change 0 < ((line₀) r).2.1 at hg
  change ((line₀) r).2.1^2 * L ≤ 64 at hq
  have hw : ‖((line₀) r).2.1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg hg.le]
    nlinarith only [hq,mul_le_mul_of_nonneg_left ha (sq_nonneg ((line₀) r).2.1),
      sq_nonneg (((line₀) r).2.1-1)]
  obtain ⟨hne,hfactor⟩ := FlatBoard.raw_factor (x:=(line₀) r) v.pos
    (p₀.grid.fit.pos (Nat.zero_le _)) hg hh.le hv hn
  refine h.raw_terminal_bound hi hr hf fr b₀ hβ hs hσ hcost hv
    (target_velocity_cost hn' ht hu hR hg hw hσt hl) ?_ ?_
  · linarith only [hH,mul_le_mul_of_nonneg_right he hσ]
  exact hj (f:=line₀) g p₀ hgood hend (h.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))).2.2
    hx fr hg hq hw hh hσ' hH hcost hv rfl (secantInput_deriv L hf) hne hfactor hD

end Gauge
end Critical.Shield.Method.Vary
