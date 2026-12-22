import PaperAlignment.FixedPatchModes
import PaperAlignment.FixedPatchRay

/-! Control on one neighbourhood of the two ends of the difference quotient.
The time increment can have either sign. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace (-N/100)
open Tangent
variable {x₁ : State}

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀


include b hmatrix in
theorem patch_readings (ha : N ≤ A) (hl : A < -w.1) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) {ε Y : ℝ} (he : 0 ≤ ε)
    (hr : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε)
    (hn : 0 < N) (hg : matrixCube (g.frozenMatrix N w x₀) (1/64))
    (hl' : 1/(8*N) ≤ g.frozenVar N w x₀)
    (hprice : let E := ε+4*Real.exp (-A)
              4*E ≤ Y ∧ (36*(4*E)*(16*N)+2*(3*E)*(16*N)^2)/d₀ ≤ Y) :
    g.LocalReadings N w v x₀ Y := by
  have hc : Continuous (fun a : Input × ℝ => ((a.1,x₀),a.2)) := by fun_prop
  have ht : Tendsto (fun a : Input × ℝ => ((a.1,x₀),a.2)) (offsets w) (offsets (w,x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto _).mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  exact (fixed_modes hw hl (allows_slice hmatrix) p).patch hn hg hl'
    (ht.eventually (p.patch_measurements h b hx₀ hmatrix ha hl hw hv he hr hs)) hprice.1 hprice.2

end Shot
open Shot


def PatchTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A < -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
    ∀ a ∈ (r.tests N n).good w, ∀ x₀ ∈ Band w (β/1024),
      matrixCube (g.frozenMatrix N w x₀) (1/64) → 1/(8*N) ≤ g.frozenVar N w x₀ →
      g.LocalReadings N w (direction a) x₀ (fieldCost 1280 N (1/24000))

theorem physical_patch (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ R : ℝ, ∀ᶠ N in atTop,
      Gain W φ m B J R (rates.height φ β J) N r →
      BoundaryValues W φ m B J R N (Real.exp (-(4*r.c*N))) →
      Core W φ m B J R N → ReferenceSpeeds W φ m B J R N r →
      PatchTests W φ m B J R N r := by
  obtain ⟨X,hX⟩ := diagonal_sites h hb hβ d
  refine ⟨X,?_⟩
  intro r hk R
  filter_upwards [hX (r:=r) hk R,large_tests W φ m B hβ,reference_budget,
    safe_diagonal W φ m (J:=J) (R:=R) hβ hc,eventually_gt_atTop (0:ℝ)] with N h₁ h₂ h₃ h₄ hN
  intro hg hn ht hp n L A g w he ha hl hu hm a hv x₀ hx hg' hl'
  have hs := h₁ hg hn g he ha hl.le hm
  have hq := hs.room.self_of_nhds
  have ht' := hs.shot
  have hA := hl.le.trans (hm.top.trans hm.short)
  have hL := h₂ A ⟨ha,by linarith only [hA,hN]⟩ g
  have hE := h₄ ht g he ha hl.le hu hm ht' hq
  obtain ⟨hv',hs'⟩ := hp n w hv (ha.trans_lt (hl.trans hu)) g he ha hl hu hm hs.room ht' hq hL hE
  exact ht'.patch_readings hq hL (band_allows q.beta hx) (band_interior q.beta (band_half q.beta hx))
    ha hl hs.room hv' (Real.exp_pos _).le hE (hs' x₀ hx _) hN hg' hl' (h₃ ha)

end Gauge
end Critical.Shield.Method.Vary
