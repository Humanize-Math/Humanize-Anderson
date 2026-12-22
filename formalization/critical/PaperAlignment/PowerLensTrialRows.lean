import PaperAlignment.PowerLensTrialBudget
import PaperAlignment.PowerLensCalibrated
import PaperAlignment.PowerLensPrepared
import PaperAlignment.PowerLensPolynomial
import PaperAlignment.PowerLensStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensTrialRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Shot Alarm.Selection Tangent.Match
open private cover_both from PaperAlignment.PowerCrudeFreeFull

local notation "PT" => UnitTorus × UnitTorus

/-- Spatial decay on every fixed polynomial window. Both endpoint heat probes have
time δ exp(2y), and no conditioning on the safe event remains. -/
theorem T_supp_short_trial_initial_separation {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/100)
    (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hgap : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    {K₀ : ℝ} (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ f : ℕ, ∃ a : ℕ, ∀ᶠ N in atTop,
      ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Board s (-A,x,0) N θ M),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      Real.exp y ≤ (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0 →
      ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      ∀ u : PT,
        let V := d.shortRowEntry hδ (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc u
        ∀ v : ℝ, v * Real.exp y ≤ dist u.1 u.2 → 0 ≤ v →
        Bound ν₀ 128 V (A^a * Real.exp (-(ρ*v)) * H + Real.exp (-(K₀+4)*A) * H) := by
  obtain ⟨a⟩ := short_initial_lenses q hδ hu
  have hδ₁ : δ ≤ 1 := hu.trans (by norm_num)
  obtain ⟨r,hp⟩ := lens_trial_prepared hδ₁ W φ m hb family.profiles a
  obtain ⟨g,hg⟩ := initial_prepared W φ m hb family.profiles
  have ht := FixedMass.talenti_sharp_sobolev_four
  refine ⟨a.γ / 2,half_pos a.pos,?_⟩
  filter_upwards [jump_safe family hh hb hgap hβ ht hc hK] with R hs
  filter_upwards [hs] with J hs
  intro f
  obtain ⟨c,hc'⟩ := lens_polynomial_cost a (f*2+4) ((f*2+4)*r)
  refine ⟨c,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hg 128 (by decide))
  filter_upwards [hs,trial_jump_short_global_moments hδ W φ m B hh hδ₁,
    eventually_ge_atTop T,hc',hp 128 (by decide)] with N hs hg hT' hprice hp₀
  intro A θ M s x d hx hrun k hk y h₁ h₂ h₃ e X H hX u V v hd hv
  have H₀ := hX.nn
  have hA := s.pos
  have hg' := (hT A (hT'.trans d.fit.low) d (neg_neg A) hx).1
  have hi := hp₀ d (neg_neg A) hx f hk y e h₁ h₂ h₃ X hX u hv hd
  have hf := (hg d (by dsimp;linarith only [hA]) hg' X hX
    (Nat.zero_le (Tangent.Radii.count N A θ)) e u).short _ (hs d hx hrun e)
  refine (cover_both (d.room.self_of_nhds.safe_meas e.bound) hi hf).mono
    (add_le_add (mul_le_mul_of_nonneg_right (hprice A d.fit.low v) H₀) (le_of_eq ?_))
  rw [mul_right_comm,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensTrialLocationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)

include uσ₁ in
/-- Conditional approximation at the actual short width on every initial
polynomial window, up to cubic distances in microscopic logarithmic units. -/
theorem T_supp_short_trial_initial_local (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ → ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ (M : ℝ) (F : ℕ),
        ∃ (a : ℕ) (τ D b : ℝ), 0 < τ ∧ 4 ≤ D ∧ 1 ≤ b ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            ∀ (p : PT) (v : ℝ), D ≤ v → v ≤ A^3 → dist p.1 p.2 ≤ v * Real.exp y / b →
            let Z := d.shortRowEntry hσ₁ (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc p
            Bound ν₀ 128 (fun z => Z z - (ν₀)[Z | (rawInfo W (testing (v*Real.exp y) p.1)).space] z)
              (A^a * Real.exp (-(τ*v)) * H + 2 * Real.exp (-(K₀+1)*A)*H) := by
  let H₀ := 256*(2*b₀+62)
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  filter_upwards [earlier_physical_short W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨L₀,c,D₀,G,L,α,_,hD₀,hG,hL,hα,hp⟩ := hp q m hs hsc family hT hh hδ hgauge
  filter_upwards [hp K₀ (by linarith only [hK]) hK',
    jump_safe family hh hb hδ hβ hT hcover hK'] with R hp hb₀
  filter_upwards [hp,hb₀] with J hp hb₀
  obtain ⟨a₀,n,r,r',l,D₁,J₁,F₁,δ,hD₁,_,_,hδ',hp⟩ := hp
  obtain ⟨D₂,J₂,F₂,δ₂,l₂,hD₂,hJ₂,hF₂,hδ₂,hpr⟩ :=
    lens_long_prepared hσ₁ uσ₁ W φ m hb family n hD₀ hG hL hα
  intro θ hθ M F
  let Z := (F:ℝ)+30
  have hZ : 30 ≤ Z := by unfold Z; linarith only [Nat.cast_nonneg (α:=ℝ) F]
  let f := largePower θ (chosenPower Z) (2*n)
  have hF : F ≤ f+2 := by
    have hu : (F:ℝ) < (f:ℝ) := lt_of_le_of_lt (by unfold Z;linarith : (F:ℝ) ≤ Z)
      (large_exponent _ _ _)
    have hF' : F < f := by exact_mod_cast hu
    omega
  obtain ⟨κ,η,_,hη,_,hp⟩ := hp hθ M
  obtain ⟨_,hp⟩ := hp K₀ Z hZ
  let ρ := δ₂ / earlierDilation n
  have he : 0 < earlierDilation n := by unfold earlierDilation;positivity
  have hρ : 0 < ρ := by unfold ρ;positivity
  have h₀' : 1 ≤ earlierDilation n*240 := by
    unfold earlierDilation
    linarith only [show (1:ℝ) ≤ 1200^(2*n) from one_le_pow₀ (by norm_num)]
  let i := F*2+4
  obtain ⟨a,hpoly⟩ := lens_probe_price hσ₁ uσ₁ q J₂ F₂ i (i*l₂)
  refine ⟨a,ρ,D₂,earlierDilation n*240,hρ,hD₀.trans hD₂,h₀',?_⟩
  filter_upwards [hp,hpr 128 (by decide),hb₀,hpoly,
    trial_jump_short_global_moments hσ₁ W φ m B hh (uσ₁.trans (by norm_num)),
    eventually_ge_atTop (64:ℝ),lens_power_eventually a] with N hp hf hb₀ hpoly hg hN hjump
  intro A C x₀ s d hr hx hrun k hk y hl hu hcut e X H hX
  have ha := hN.trans d.fit.low
  have hA : 1 ≤ A := by linarith only [ha]
  have hH := hX.nn
  have hA₀ : 1 ≤ (⌊A⌋₊:ℝ) := by
    linarith only [ha,Nat.lt_floor_add_one A]
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA₀ hF) (d.fit.pos (Nat.zero_le _)).le)
  obtain ⟨D,E₀,Y,F',hm₁,hp₁,hm₂,hp₂,_,hw⟩ := hp.2 d hr hx hrun
  obtain ⟨e',hread⟩ := hw hk y hl hu
  obtain ⟨hb',_,_⟩ := hread.2.2.1 hcut'
  obtain ⟨_,hpos,hsize⟩ := d.earlier_board_strength hx
  have hw₀ : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  intro p v hv₁ hv₂ hd Z'
  have hu₀ : 0 ≤ v := by linarith only [hD₀,hD₂,hv₁]
  have hu₁ := mul_le_mul_of_nonneg_right hv₁ (Real.exp_pos y).le
  have hu₂ := mul_le_mul_of_nonneg_right
    hv₂ (Real.exp_pos y).le
  have htest := hf d hr hx F hk y e hl hu hcut hb' hread.1 p.1 hu₁ hu₂
  change (ν₀).real D ≤ 2*Real.exp (-(256*(2*b₀+62))*A) at hp₂
  rw [←hprice] at hp₂
  have hc := lens_short_risk (d:=d) (y:=y) K hK' hA (hb₀ d hx hrun e) hp₂ hp₁
  rw [←div_div] at hd
  have hbound := lens_long_local (d:=d) (e:=e) hσ₁ p htest hm₂ hm₁ hc hA hH
    (by positivity) hd (hg d hw₀ hv X hX (Nat.zero_le _) e p)
  have hbill := hpoly A d.fit.low
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ‖lensFirstTariff hσ₁ uσ₁ q A J₂ F₂ i (i*l₂)‖ + 1)] at hbill
  exact hbound.mono (lens_trial_probe_cost (s:=s) (y:=y) (u:=v) (n:=n) hK hK' _ hX.nn hX.short hδ₂ hbill (hjump A d.fit.low))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
