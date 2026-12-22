import Critical.TangentDuoPlateWide
import Critical.TangentDuoPlateReturn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance plateSampleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateSampleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)

/-- The old reading is retained with a calibration index fixed before
observing any of the later sensor responses. -/
def Sampled (j k l i n o : ℕ) (X : Column) (v : Input) (a H c : ℝ) :=
  ∀ x : UnitTorus, ∃ Y : (ℕ → Ω) → ℝ,
    Allowance W (sensorRadius s l) 128 Y (A^(ticket o n)*H/a) (Real.exp ((c+16)*A))
      0 (Real.exp (-33*A)) ∧ ∀ᵐ z ∂ν₀, z ∈ (h.safe ((level) (j+1))) →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) ((level) (j+1)) n o A →
      h.FrozenVacant z x (300*((A^2*rad k))) (s.grid.t (i+1)/8) i ((level) k) →
        ∀ p : Ends, dist p.1 x ≤ (A^2*rad k) → dist p.2 x ≤ (A^2*rad k) →
          ‖Reading.report (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).positive
            (b.earlierMark (b.panelIndex j i) X v a (s.flat_shot b.grid k) z) p‖ ≤ a*‖Y z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem plate_volume (hA : 16 ≤ A) (hl : l ∈ b.faces j) (hk : k ≤ j) :
    A^2*(tube) ≤ A^30*((2/5*sensorRadius s l)/4) := by
  have ha := s.pos
  have h₀ := b.terminal_levels hk
  have h₁ := Finset.mem_Ico.mp hl
  have hℓ : l+1 ≤ s.grid.k := h₁.2.trans_le (s.flat_shot b.grid (j+1)).bound
  have hx : rad k ≤ Real.sqrt (s.grid.t (l+1)) := by
    refine (Real.exp_le_exp.mpr ((rk).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (h₀.trans h₁.1))))).trans_eq ?_
    rw [Mesh.logPoint,min_eq_left hℓ,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  have hpow : 10 ≤ A^6 := by
    have h : 1 ≤ A := by linarith
    exact (by linarith only [hA] : (10:ℝ) ≤ A).trans (le_self_pow₀ h (by decide))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg A))
    (sq_nonneg A)).trans ?_
  unfold sensorRadius
  calc
    _ = 10*(A^4*(Real.sqrt (s.grid.t (l+1))/10)) := by ring
    _ ≤ A^6*(A^4*(Real.sqrt (s.grid.t (l+1))/10)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by field_simp; ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem face_eq_plate (hi : i+1 < s.grid.k) :
    h.contact (s.full_trial hi).bound (s.full_trial hi).arc =
      h.contact (Nat.lt_of_succ_lt hi).le (s.grid.arc_right i) := by
  have hu {l m : ℕ} (e : l = m) (hl : l ≤ s.grid.k) (hm : m ≤ s.grid.k)
      (ht : s.grid.logPoint (i+1) ∈ s.grid.arc l) (ht' : s.grid.logPoint (i+1) ∈ s.grid.arc m) :
      h.contact hl ht = h.contact hm ht' := by subst m; rfl
  exact hu (first_full s hi) _ _ _ _

set_option maxHeartbeats 1300000 in
theorem plate_sample
    (hd : DecisionJets W φ m B) (hd' : CommonDecision h)
    (hl : l ∈ b.faces j) (hk : k ≤ j) (hi : b.Distant k l o i)
    (hi' : i+1 < s.grid.k)
    (hsl : Alarm.Thermal.Slender (time₁)) (hwide : tube ≤ 1)
    {ε U D' κ' : ℝ} {w₁ : ℕ}
    (he : 0 ≤ ε) (hu : 0 ≤ U) (hp : FrozenWindow s o n U K (c+42) C ε D' κ' w₁)
    (ha : 0 < a) {γ L : ℝ} (hL : 0 < L) (hγ : 0 < γ) (g : LegRule q)
    (h₁ : c+42 ≤ g.γ*A) (h₂ : c+42 ≤ γ*A) (h₃ : pressure m g L ≤ A)
    (hw : ∀ z y, WarmLeg (h.contact (rk).bound (rk).arc) z y A L γ)
    (ht : 1/(s.grid.t (i+1)) ≤ Real.exp (3*A))
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+64)*A)))
    (hr : 0 < sensorRadius s l) (hr' : sensorRadius s l/4 ≤ 1)
    (hA : 16 ≤ A) (hβ : 4/β^2 ≤ Real.exp A)
    (hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (hc : 20 ≤ c) (hv : ‖v‖ ≤ Real.exp (8*A)*a)
    (hbig : b.PanelWide (k₀) X v a (Real.exp A*a) c)
    (hview :
      let y := s.full_trial hi'
      let d := h.contact y.bound y.arc
      let T := b.earlierMark (k₀) X v a y
      Nonempty (View P d T (S₁) a (A^2*H/a) (Real.exp ((c+14)*A))) ∧
        Close W d T (S₁) a (sensorRadius s l) (Real.exp (-39*A)))
    (hticket :
      let d := h.contact (Nat.lt_of_succ_lt hi').le (s.grid.arc_right i)
      let T := fun z => sandwich d z v.2.1 (b.earlierJet (k₀) X v a i z)
      ∀ p : View P d T (S₁) a (A^2*H/a) (Real.exp ((c+14)*A)),
      Close W d T (S₁) a (sensorRadius s l) (Real.exp (-39*A)) → 0 < a → MeasurableSet (S₁) →
      0 < sensorRadius s l → sensorRadius s l/4 ≤ 1 →
      (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+64)*A)) →
      0 < (tube) → A^2*(tube) ≤ A^30*((2/5*sensorRadius s l)/4) → (tube)^2 ≤ A^(o+4)*d.S →
      1/d.S ≤ Real.exp (3*A) →
      ∀ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp ((c+6)*A)) →
      ∀ x : UnitTorus, Allowance W (sensorRadius s l) 128 (p.due o n A (tube) g.κ (c+42) Z x)
        (A^(ticket o n)*H/a) (Real.exp ((c+16)*A)) 0 (Real.exp (-33*A))) :
    b.Sampled j k l i n o X v a H c := by
  let d := h.contact (Nat.lt_of_succ_lt hi').le (s.grid.arc_right i)
  have ht₀ : d.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Mesh.logPoint,min_eq_left hi'.le,
      Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),Real.sq_sqrt (s.grid.pos _).le]
  have hvol := b.plate_volume hA hl hk
  have hleft := (b.terminal_levels hk).trans (Finset.mem_Ico.mp hl).1
  have hlast := (Finset.mem_Ico.mp hl).2
  have ht' : 1/d.S ≤ Real.exp (3*A) := by rwa [ht₀]
  have hind := b.recorded_level hl (hi.2.1.trans_le hleft) hi.1
  have hfull := face_eq_plate (h:=h) hi'
  have hT : b.earlierMark (k₀) X v a (s.full_trial hi') =
      fun z => sandwich d z v.2.1 (b.earlierJet (k₀) X v a i z) := by
    funext z
    have he := b.earlier_face hi' (hd'.face i _) (k₀) X v a z
    rw [hd'.face i _] at he
    exact he.symm
  dsimp only at hview
  rw [hfull,hT] at hview
  obtain ⟨⟨p⟩,hp'⟩ := hview
  obtain ⟨Z,hZ,hz⟩ := PanelWide.all_costs b hbig hc ha hv hA hβ hcount hacc (s.full_trial hi')
    (by rwa [hfull])
  rw [hT] at hz
  have hB := (s.flat_shot b.grid (j+1)).bound
  have hj : (before) < s.grid.k := (hleft.trans_lt hlast).trans_le hB
  have hs₀ := h.safe_meas hB
  have hn := s.pos
  have ht₁ : 0 < (rad k) := Real.exp_pos _
  have hgap := hi.2.2.2.1
  have hcmp := hi.2.2.2.2
  have hu' : 4*s.grid.t (i+1) ≤ (rad k)^2 := by
    refine (mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le).trans hgap
    exact (by linarith only [hA] : (4:ℝ) ≤ A).trans (le_self_pow₀ (by linarith) (by decide))
  have hr₂ : (tube)^2 ≤ A^(o+4)*d.S := by
    rw [ht₀]
    exact (show (tube)^2 = A^4 * (rad k)^2 by ring).le.trans
      ((mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ A^4)).trans_eq (by rw [pow_add];ring))
  have hpay := hticket p hp' ha hs₀ hr hr' hs (by positivity) hvol hr₂ ht' Z hZ
  have hrestart := p.restart hi.2.1 hj (rk).arc hcmp hu' hsl hwide he hu hp (hleft.trans_lt hlast).le
    (hd'.face i _) hd'.mask ha hL hγ g h₁ h₂ h₃ v (fun z i => b.earlierJet (k₀) X v a i z)
  have hfollow := b.posted_follows (i:=i) (k:=(k₀)) hd (hd'.jet v) X a (rk).bound
    (fun u hu => b.terminalMotion_off X (hind.le.trans hu))
  have hf := (ae_restrict_iff' (h.safe_meas (rk).bound)).mp hfollow
  intro x
  refine ⟨_,hpay x,?_⟩
  filter_upwards [hrestart,hf,hz] with z hres hfol hzz
  intro hzs hcloud hquiet q₁ hy hz'
  have hy₀ := hres hzs hcloud (hfol (Shot.later_safe h (hleft.trans_lt hlast).le hzs))
    (hw z) (Z z) hzz.1 hzz.2.1 hzz.2.2 x hquiet q₁ hy hz'
  exact hy₀.trans (mul_le_mul_of_nonneg_left
    ((p.due_ge o n hn.le (tube) g.κ (c+42) Z x z).trans (le_abs_self _)) ha.le)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

