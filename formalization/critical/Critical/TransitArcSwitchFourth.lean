import Critical.TransitArcSwitchRows
import Critical.TransitArcProbeLeft

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcFinalProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

open Alarm.Mass.Force
variable {U γ : ℝ}

def SwitchFourth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N γ D : ℝ) : Prop :=
  ∀ {A M : ℝ}, M ∈ Icc (N/2) (4*N) → M = (⌊A⌋₊:ℝ)+1 →
    ∀ (s : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-γ*N) R →
    s.Shot (-γ*N) → v.Shot (-γ*N) →
    (∀ a : c₀, Solution (s.rolling M x) (s.grid.firstFace (-γ*N)) (-γ*N) a →
      FourthBound (supply P) (switchModes a (-γ*N) 0) D) ∧
    (∀ b : c₀, Solution (v.sample x) (v.grid.firstFace (-γ*N)) (-γ*N) b →
      FourthBound (supply P) (switchModes b (-γ*N) 0) D)

theorem all_probes (h : Shield.Spatial.ScarceAt W φ m 2 B J U)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J U M) :
    ∀ᶠ M in atTop, ∀ k, lowProbe k → ProbeEstimate W φ m B J U M k := by
  have hh : ∀ᶠ M in atTop, ∀ i j : Fin 4,
      ProbeEstimate W φ m B J U M (Difference.direction i j) ∧
      ProbeEstimate W φ m B J U M (-Difference.direction i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (probe_estimate _ h hv).and (probe_estimate _ h hv)
  filter_upwards [hh,probe_estimate 0 h hv] with M hh h₀ k hk
  rcases hk with rfl | ⟨i,j,rfl|rfl⟩
  · exact h₀
  · exact (hh i j).1
  · exact (hh i j).2

private theorem fixed_plane_at {i : ℕ} {a : Course (Space Ω) m}
    {b : c₀} (hs : Solution a i y b) (k : Grid 4) :
    modeResponse b (torusOperatorMode 1 k) (Meter.refSum (RealAxis.HeatSymbol.time (-y)) 0 k) =
      Shield.Spatial.fixedPlane k b := by
  have he : RealAxis.HeatSymbol.time (-y) = b.S := by rw [← hs.time,neg_neg]; rfl
  rw [he]
  rfl

theorem tests_of_fourth (hr : 40 ≤ R) (hu : 12*R ≤ U)
    (hb : 4*β ≤ γ) (h : Shield.Spatial.ScarceAt W φ m 2 B J U)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J U M) :
    ∀ᶠ N in atTop, ∀ D, SwitchFourth W φ m B J R N γ D →
      SwitchTests W φ m B J R N γ (400/β) D := by
  have hp : 0 < R := by linarith only [hr]
  have hη : β ≤ γ/2 := by linarith only [hb,q.beta]
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hv.and (all_probes h hv))
  have hi := incoming_of_available hp (by linarith only [hu,hr] : 6*R ≤ U) hv
  obtain ⟨T',hT'⟩ := eventually_atTop.mp hi
  filter_upwards [eventually_ge_atTop (2*T+2),eventually_ge_atTop (2*T'+2),
    eventually_gt_atTop (0:ℝ)] with N hN hN' hn D hf A M hm he s v x hx hh p p'
  have ha : T ≤ A := by linarith only [he,hm.1,hN,Nat.floor_le s.pos.le]
  have ha' : T' ≤ A := by linarith only [he,hm.1,hN',Nat.floor_le s.pos.le]
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  have hy : -γ*N ≤ -β*M := by
    linarith only [mul_le_mul_of_nonneg_right hb hn.le,
      mul_le_mul_of_nonneg_left hm.2 q.beta.le]
  obtain ⟨h₁,h₂⟩ := hf hm he s v hx hh p p'
  have hc := switch_prefix (g:=s) (hT' A ha') le_rfl he hx hy hr hh le_rfl
  obtain ⟨d⟩ := left_approach s he hx hp hc
  constructor
  · intro a h₀
    refine ⟨h₁ a h₀,?_⟩
    intro k hk
    rw [fixed_plane_at h₀]
    have hi' : Face (s.rolling M x) (-γ*N) (s.grid.firstFace (-γ*N)) := ⟨p.bound,p.arc⟩
    exact d.fixed_column (fun l h => (hT l (ha.trans h)).2 k hk)
      (fun l h => (hT l (ha.trans h)).1) hk hη hp hu le_rfl hy hi' h₀
  intro b h₀
  refine ⟨h₂ b h₀,?_⟩
  intro k hk
  rw [fixed_plane_at h₀]
  have hface := p'.sample_face x
  refine probe_column ((hT M (ha.trans hl)).2 k hk) v hx hk hη hface ?_ h₀
  intro i hi t ht ht'
  exact (hh i (hi.trans hface.bound) t ht ht').trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hu,hr]) (v.sample x).i.variance_pos)

end Gauge
end Critical.Shield.Method.Vary
