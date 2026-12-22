import Critical.TransitBoardRawPrice
import Critical.TransitBoardRawTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def RawJumpAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R θ S A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x v : State} {u t H σ : ℝ} {f : ℝ → State}
    (h : s.Room (-A,x,0)) (p : FlatBoard h θ S),
    p.good = h.safe (s.grid.firstFace (-β*A)) → p.MeasuredEnd →
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x → s.FreeLevel x →
    0 < x.2.1 → x.2.1^2 * A ≤ 64 → ‖x.2.1‖ ≤ 1 →
    0 < H → 0 < σ → H ≤ A*σ → 48*(1024/β^2)*‖v.2.2‖ ≤ σ →
    ‖((0,v,0):Input)‖ ≤ Real.exp (4*A)*H →
    f t = x → HasDerivAt (fun z => (-A,f z,(0:State))) (0,v,0) t →
    let r := Tangent.Radii.radius A A θ 0
    let X := fixedColumn r x.2.1 v
    X ≠ 0 → |Shot.factor A r x.2.1 X| ≤ H →
    (∀ i ≤ p.grid.part.count, p.terminalRows.D i X ≤ H) →
    ∀ i, s.terminalCut ≤ i → i < s.grid.k → s.grid.logPoint (i+1) = -β*A →
      RightSlope (fun z => s.jumpAt i (f z)) t ((σ/3)/2)

namespace FlatBoard

theorem raw_factor {x v : State} {r : ℝ} (ha : 0 < A) (hr : 0 < r)
    (hg : 0 < x.2.1) (hh : 0 ≤ H) (hv : ‖((0,v,0):Input)‖ ≤ Real.exp (4*A)*H)
    (hne : v ≠ 0) :
    let X := fixedColumn r x.2.1 v
    X ≠ 0 ∧ |Shot.factor A r x.2.1 X| ≤ H := by
  intro X
  have he : forward r x.2.1 X = -((0,v,0):Input) := fixedColumn_eq hr hg _
  have hn : forward r x.2.1 X ≠ 0 := by
    rw [he,neg_ne_zero]
    intro h
    exact hne (congrArg (fun z : Input => z.2.1) h)
  constructor
  · intro hx
    apply hn
    rw [hx,map_zero]
  · rw [abs_of_pos (Shot.factor_pos _ _ _ _),Shot.factor,if_neg hn,he,norm_neg]
    refine max_le (by change |(0:ℝ)| ≤ H; rwa [abs_zero]) ?_
    rw [div_le_iff₀ (Real.exp_pos _),mul_comm H]
    exact hv.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [ha])) hh)

include q in
theorem raw_arc {θ σ : ℝ} (fit : Fit (A₀) (A₀) θ)
    (e : Ends (β/2) D₀ (j+1) w y) (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : 0 < σ) (hu : (cost₀) ≤ σ)
    (hg' : 1 ≤ (w₀).2.1.2.1 * Real.sqrt (A₀))
    (h₀ : |(v₀).1| * (Tangent.Radii.radius (A₀) (A₀) θ 0)^2 ≤ H)
    (hJ : 4*H < J*σ) :
    ∃ (p : ℝ → State) (l : ℝ) (Z : Coordinates.Kinetic),
      p 0 = levelState j w y f t ∧ ‖Z‖ ≤ 1 ∧
      cellMassSpeed (A₀) (A₀) J σ p 0 ∧ |σ⁻¹*l| ≤ 800/Real.sqrt (A₀) ∧
      arcDirection p 0 l (σ • Z) = -(v₀) := by
  have hkin : ‖(v₀).2.2‖ ≤ (cost₀) :=
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (scale_pos _).le)
  let x := levelState j w y f t
  let v := -(v₀)
  let p := fun u : ℝ => (x.1 + u*v.1,x.2)
  have he : deriv (fun u => (p u).1) 0 = v.1 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add x.1).deriv
  refine ⟨p,v.2.1,σ⁻¹ • v.2.2,?_,?_,?_,?_,?_⟩
  · simp [p,x]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs,mul_one]
    change ‖-(v₀).2.2‖ ≤ σ
    rw [norm_neg]
    exact hkin.trans hu
  · rw [cellMassSpeed,he]
    change |σ⁻¹*(-(v₀).1)*(Real.exp (-(A₀)))^2| < _
    exact fixed_mass_speed fit hs (by rw [abs_neg]; exact h₀) hJ
  · change |σ⁻¹*(-(v₀).2.1)| ≤ _
    rw [mul_neg,abs_neg]
    exact fixed_parameter_speed (scale_pos _) hs hg' hu
      (fixed_coupling (f:=f) e d (by linarith only [q.short]) hm ht)
  · rw [arcDirection,he,smul_inv_smul₀ hs.ne']


def rawCost (β R : ℝ) := 2400*R + 48*(1024/β^2)

theorem raw_terminal {θ S σ : ℝ}
    (p : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S)
    (hgood : p.good = h.safe (g.grid.firstFace (t₀))) (hend : p.MeasuredEnd)
    (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (b : g.Large X (A₀)) (hb : β/2 ≤ 1/100) (hs : radiusTime (t₀) ≤ β/2)
    (pt : g.LevelPoint w y f t) (hf : g.FreeLevel (levelState j w y f t))
    (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hcost : rawCost (β/2) R*(cost₀) ≤ σ/3)
    (hv : ‖((0,(v₀),0):Input)‖ ≤ Real.exp (4*(A₀))*H)
    (hH : H ≤ (A₀)*σ) (he : 12*(A₀) ≤ Real.exp (5*(A₀)))
    (ha : 64 ≤ (A₀))
    (hj : RawJumpAt W φ m.half B J (2*R) θ S (A₀))
    (hD : let Y := fixedColumn (Tangent.Radii.radius (A₀) (A₀) θ 0) (w₀).2.1.2.1 (v₀)
          ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ H) :
    g.TerminalControl (levelState j w y f t) (-(v₀)) σ := by
  by_cases hn : (v₀) = 0
  · rw [hn,neg_zero]
    intro h hw p
    rw [show ((0:ℝ),(0:State),(0:State)) = (0:Input) by rfl,map_zero,mul_zero,abs_zero]
    exact hσ
  have hh : 0 < H := by
    have hz : ((0,(v₀),0):Input) ≠ 0 := fun h => hn (congrArg (fun z : Input => z.2.1) h)
    exact pos_of_mul_pos_right ((norm_pos_iff.mpr hz).trans_le hv) (Real.exp_pos _).le
  have hσ' := pos_of_mul_pos_right (hh.trans_le hH) (scale_pos _).le
  have h₀ := (naturalSize_bound (w:=w) (y:=y) (show 1 ≤ (A₀) by linarith only [ha])).1
  have ht' := Ioo_subset_Icc_self ht
  have hx := path.safe t ht'
  obtain ⟨hg,hq⟩ := Plate.coupling (plate_at_base hx) (scale_pos _) le_rfl
  change 0 < (w₀).2.1.2.1 at hg
  change (w₀).2.1.2.1^2 * (A₀) ≤ 64 at hq
  have hw : ‖(w₀).2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg hg.le]
    nlinarith only [hq,mul_le_mul_of_nonneg_left ha (sq_nonneg (w₀).2.1.2.1),
      sq_nonneg ((w₀).2.1.2.1-1)]
  have hkin : ‖(v₀).2.2‖ ≤ (cost₀) :=
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (scale_pos _).le)
  have hc : 0 ≤ 1024/(β/2)^2 := by positivity
  unfold rawCost at hcost
  have hkc : 48*(1024/(β/2)^2)*‖(v₀).2.2‖ ≤ σ := by
    refine (mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ 48*(1024/(β/2)^2))).trans ?_
    linarith only [hcost,hσ,mul_nonneg hR h₀]
  obtain ⟨hne,hfactor⟩ := raw_factor (x:=(w₀).2.1) (scale_pos _) (p.grid.fit.pos (Nat.zero_le _))
    hg hh.le hv hn
  refine fixed_terminal path ht e d hm b hb hs pt hf hσ ?_ hv ?_ ?_
  · linarith only [hcost,mul_nonneg hc h₀]
  · linarith only [hH,mul_le_mul_of_nonneg_right he hσ]
  · exact hj (f:=levelState j w y f) h p hgood hend (path.level t ht') hx hf hg hq hw hh hσ' hH
      hkc hv rfl pt.velocity hne hfactor hD

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
