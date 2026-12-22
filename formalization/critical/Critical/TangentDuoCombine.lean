import Critical.TangentDuoSimultaneous

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoCombineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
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



variable {h : s.Room w} {D₀ : ℝ}





open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

theorem norm_kinetic_small : ∀ᶠ M : ℝ in atTop, ∀ {β J : ℝ} {x : State},
    Trajectory.Body.Safe β J M x → ‖kinetic x‖ ≤ Meter.radius := by
  have ht : Tendsto (fun M : ℝ => 1/Real.sqrt M) atTop (𝓝 0) :=
    by
      have h₀ : Tendsto (fun M : ℝ => Real.sqrt M) atTop atTop := by
        simpa only [Real.sqrt_eq_rpow] using
          (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
      exact tendsto_const_nhds.div_atTop h₀
  filter_upwards [ht.eventually (ge_mem_nhds Meter.radius_pos)] with M hM
  intro β J x hx
  exact hx.small.trans hM

theorem coupling_band (p : Fit N A θ) (hx : Trajectory.Body.Safe β J A x) :
    N*x.2.1^2 ∈ Icc (2:ℝ) 64 := by
  have hl := Real.two_le_pi.trans hx.strength.1
  have hu : x.2.1 * Real.sqrt A ≤ 8 := hx.strength.2.trans (by linarith only [Real.pi_le_four])
  have ha := zero_le_one.trans (p.positive.le.trans p.low)
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 2
  have h₂ := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 2).trans hl) hu 2
  rw [mul_pow,Real.sq_sqrt ha] at h₁ h₂
  exact ⟨by linarith only [h₁,mul_le_mul_of_nonneg_right p.high (sq_nonneg x.2.1)],
    by linarith only [h₂,mul_le_mul_of_nonneg_right p.low (sq_nonneg x.2.1)]⟩

theorem plate_grow (hj : 0 ≤ J) (hx : Trajectory.Body.Safe β J A x) :
    (-A,x,(0:State)) ∈ Plate β J A := by
  have hs : Trajectory.Body.Safe β (2*J) A x := by
    refine ⟨hx.toInside,hx.bound.trans_le ?_,hx.clock,hx.small⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hj]) (sq_nonneg _)) (sq_nonneg _)
  have hp := plate_at_base hs
  rwa [show 2*J/2 = J by ring] at hp

/-- A common boundary argument for the two measured point laws. The
two scalar estimates are normalized by the trial height. -/
theorem SensorSetup.path_under_steps {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ K₀ ξ H δ : ℝ, 0 ≤ C₀ → 0 ≤ K₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.room.self_of_nhds.ScalarRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a ∧
        d.room.self_of_nhds.EndRates e r₀ N a K₀ ∧ d.PairSteps p e C a) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.grid_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with J hf hJ
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hpf hfc hfd C₀ K₀ ξ H δ hC₀ hK₀ hξ hH hξH hδ₀ hd'
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  obtain ⟨T,hT'⟩ := eventually_atTop.1 norm_kinetic_small
  filter_upwards [hf C f d₀ hC hpf hfc hfd,regime (zero_le_one.trans hC) hθ hu,
    eventually_ge_atTop T,simultaneous W φ m B hβ hJ hR hC C₀ hK₀ hpf hθ hu hδ₀ hd' hξ hH hξH d₀]
    with N hf hr hN hk
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have hkin := hT' A (hN.trans d.fit.low) hx
  have hband := coupling_band d.fit hx
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro i hi' t ht _
    have h₀ := hi.bound i hi' t ht
    linarith only [h₀,abs_nonneg (heightAt (s.sample (b r)) P i t)]
  refine hf d hsig hline (plate_grow hJ hx) hr hg' hq hs hmass hL hsl hrun p hD₀ ?_
  intro a ha h₁ h₂ h₃
  obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hs ha.le hmass hL hsl
  obtain ⟨herr,hend,hstep⟩ := hsteps a ha h₁ h₂ h₃ hL' hm' hl'
  have hk' := hk d p hpath hi hx fr hkin hband (hs.trans ha) hL' hm' hl'
  rw [he] at hk'
  exact hk' (hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀)) herr hend h₃ hstep

end Board
end Gauge
end Critical.Shield.Method.Vary
