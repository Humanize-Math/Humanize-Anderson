import PaperAlignment.CommonSafeBoard
import PaperAlignment.CommonSafeStations
import Critical.SpatialRestartOrbitFrostClaim
import Critical.TransitArcScalarRecheck
import Critical.TransitArcScalarMeasured

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeOFrostClaimFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1570000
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

open Cubic.Feed (endPrice traceBudget)

theorem SensorSetup.safe_frost_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ U : ℝ, 0 ≤ U ∧
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 → 16*θ ≤ ε →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ ξ H : ℝ, 0 ≤ C₀ → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      ‖kinetic (b r)‖ ≤ 1/Tangent.Origin.root N^50 → ‖kinetic (b r)‖ ≤ Meter.radius →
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
      (∀ a ≥ σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.ReturnedSamples p e a) →
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^ε*σ/2) ∧
      ∀ y ∈ Icc (-A/100) (-(2*β)*A),
        d.room.self_of_nhds.RotatingArc e L y N σ f d₀ (scalarFactor C₀ R U) 106 := by
  obtain ⟨c,hc,hc',hf⟩ := h.safe_path_under_rows hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  have hw := h.fluctuate hcover hsc hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hf,hw,eventually_ge_atTop (0:ℝ)] with R hf hw hR
  filter_upwards [hf,hw,eventually_ge_atTop (0:ℝ)] with J hf hw hJ
  obtain ⟨U,hU,hf⟩ := hf
  refine ⟨U,hU,?_⟩
  intro θ M hθ hθ' hu
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ ξ H hC₀ hξ hH hξH
  let K₀ := endCharge C₀ R U
  have hK₀ : 0 ≤ K₀ := endCharge_nonneg hC₀ hR hU
  have hu' : θ ≤ 1/5000 := by linarith only [hθ']
  have htu : 8*f < 3*β/4 := by linarith only [hfc,hc',q.beta]
  obtain ⟨T,hT'⟩ := eventually_atTop.1
    (warm_switch_laws W φ m B d₀ (by linarith only [hβ] : β ≤ 1)
      family.profiles hpf htu)
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ ξ H 0 hC₀ hξ hH hξH le_rfl (by norm_num),
    hw θ M hθ hθ' C f d₀ hC hc₀ hpf (hfc.trans hc') C₀ K₀ H hC₀,
    tail_fine W φ m B J hβ hJ hε hθ hu C C₀ K₀ H hC hc₀ hC₀,
    pair_thresholds hC hθ hu' q.beta C₀ K₀ H J R,eventually_ge_atTop T]
    with N hf hw ht hthr hN
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx hsmall hhkin fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  have hthr₀ := hthr A d.fit.low
  have hswitch : WarmSwitchLaw W φ m B f d₀ A := hT' A (hN.trans d.fit.low)
  obtain ⟨hprob,hearly,hlate,hsize,_,hend,hrest⟩ :=
    hf d p hsig hline hD₀ hpath hi hx hsmall fr (v:=v) (L:=L) hs hL hmass hsl hpay
      (by
        intro a ha hearly hlate hprob hL' hm' hl' hrow
        have hret := hsteps a ha.le hearly hlate hprob hL' hm' hl' hrow
        have he := (enlarged_direction hs ha.le hmass hL hsl).2.2.2
        have hfl := hw d p hsig hline hpath hi hx fr (v:=v) (L:=((σ/a) • L))
          (hs.trans ha) hL' hm' hl'
        rw [he] at hfl
        exact hfl hearly hlate hprob hrow hret)
  have he : -(2*β)*A ∈ Icc (-A/100) (-(2*β)*A) :=
    ⟨by linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le],le_rfl⟩
  have hband := coupling_band d.fit hx
  have hrow := d.spun_rows p hpath hthr₀ hi hx fr hhkin hband hs hL hmass hsl hJ hR hpf
    hC₀ hK₀ (le_refl 0) (by norm_num) hξ hH hξH hpay hprob ⟨_,_,hsize,hrest _ he⟩ hend
  have hret := hsteps σ le_rfl hearly hlate hprob
    (by rw [div_self hs.ne',one_smul];exact hL) hmass hsl hrow
  exact ⟨ht d p hpath hthr₀ hi hx fr hs hL hmass hsl hswitch hprob hrow hret.tail,
    fun y hy => ⟨θ,d.fit,hprob,hrest y hy⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeRecheckFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Cubic.Feed (endPrice traceBudget)


theorem SensorSetup.safe_return_grids {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ D₀ > (0:ℝ), ∀ᶠ N in atTop,
    ∀ {A y r v σ C₀ f d₀ U H : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.SafeOrbitSite b r v y N σ J R C₀ L →
      PathInputs W φ m B J R f d₀ N A hβ →
      PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ (endCharge C₀ R U) H hβ →
      ∃ (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
        d.DecisionSignals ∧ d.SensorLine ∧
        d.Recheck (b:=b) (r:=r) p L J R C₀ U H v σ f d₀ := by
  have hc := h.transfer_paired hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [hc] with R hc
  filter_upwards [hc,eventually_ge_atTop (0:ℝ)] with J hc hJ
  intro θ hθ ht
  have hu : θ ≤ 1/5000 := ht.trans (by norm_num)
  filter_upwards [hc θ hθ ht,eventually_gt_atTop (0:ℝ)] with M hc hM
  intro D₀ hD₀
  filter_upwards [hc,Tangent.Radii.regime (le_refl 0) hθ hu,
    paired_grids (W:=W) (φ:=φ) (m:=m) (B:=B) hβ hθ hu hM hD₀,
    eventually_ge_atTop |D₀|] with N hc hr hgr hn
  intro A y r v σ C₀ f d₀ U H s b L site hp hpair
  obtain ⟨d,p,hd,hp',hfil,hmend⟩ := hgr site.lower site.upper site.free.around
  have hline : d.SensorLine :=
    ⟨fun _ h' => d.room.self_of_nhds.rate_sensor h',
      fun l h' => d.room.self_of_nhds.contact_sensor h'.le (s.grid.arc_right l)⟩
  have hstep := hpair d p hd hp' hfil hmend d.sensor_signals hline (hn.trans site.lower) hp
  have hband := coupling_band d.fit site.safe
  have hg' := (hp.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hcut : -A/100 < -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hroll : Through (s.rolling A (b r)) P (-A/100) (2*R) := by
    apply (s.through s (b r) le_rfl rfl hcut).mpr
    intro i hi t ht₀ _
    have h₀ := site.interior.bound i hi t ht₀
    linarith only [h₀,abs_nonneg (heightAt (s.sample (b r)) P i t)]
  refine ⟨d,p,d.sensor_signals,hline,?_⟩
  intro a ha hearly hlate hprobe hL hm hl hrow
  have hgot := hstep a ha hearly hlate hprobe hL hm hl hrow
  have he : a • ((σ/a) • L) = σ • L := by
    rw [smul_smul,mul_div_cancel₀ _ (site.positive.trans_le ha).ne']
  have ht' := hc d (plate_grow hJ site.safe) hr hg' hq
    (v:=v) (L:=(σ/a) • L) (site.positive.trans_le ha) hm hL hl
  rw [he] at ht'
  exact ⟨hgot.free,ht' hearly hroll,hgot.tail⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open Cubic.Feed (endPrice traceBudget)

def SafePairedRuns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ C₀ ≥ (0:ℝ), ∀ U ≥ (0:ℝ), ∀ η > (0:ℝ),
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ᶠ M in atTop,
    ∀ c > (0:ℝ), ∀ F ≥ (0:ℝ), ∀ G ≥ (0:ℝ),
      ∃ f d₀ H D₀ : ℝ, 0 < f ∧ f ≤ c ∧ F ≤ d₀ ∧ G ≤ H ∧ 0 < D₀ ∧
        ∀ᶠ N in atTop, ∀ {A y r v σ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.SafeOrbitSite b r v y N σ J R C₀ L →
          PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ (endCharge C₀ R U) H hβ

theorem SensorSetup.safe_paired_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, SafePairedRuns W φ m B R hβ → Batch.SafeAdaptiveWindows W φ m B R ξ := by
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  have ht := h.safe_return_grids hcover hsc hB family hnorm hT hh hδ hβ hg
  obtain ⟨c,hc,hc',hf⟩ := h.safe_frost_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
    (by positivity : 0 < ξ/1024)
  have hw := h.safe_frost_windows hwidth hsc hB family hnorm hT hh hδ hβ hg hd hξ hu₀
  filter_upwards [hf,hw,ht,eventually_ge_atTop (0:ℝ)] with R hf hw ht hR
  intro hrun
  filter_upwards [hf,hw,ht,hrun,path_inputs W φ m family hB hT hβ hR] with J hf hw ht hj hi
  obtain ⟨U,hU,hf⟩ := hf
  intro C₀ hC₀ β₀ hβ₀
  obtain ⟨θ,hθ,hθ',hr⟩ := hj C₀ hC₀ U hU (min (ξ/100000) (1/5000000000)) (by positivity)
  obtain ⟨hθ₀,hθ₁⟩ := le_min_iff.mp hθ'
  obtain ⟨M,hr,ht⟩ := (hr.and (ht θ hθ hθ₁)).exists
  have hu : 16*θ ≤ ξ/1024 := by linarith only [hθ₀,hξ]
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ₁ hu
  obtain ⟨α,hα,hα₀,hw⟩ := hw θ M hθ hθ₁ hθ₀ β₀ hβ₀
  obtain ⟨K',hK'⟩ := Meter.leading_bounds.exists
  obtain ⟨G,hG⟩ := eventually_atTop.1
    (Meter.leading_bounds.and (eventually_ge_atTop (2*K'/β)))
  obtain ⟨f,d₀,H,D₀,hf₀,hfc,hF',hH',hD,hr⟩ :=
    hr c hc F (by linarith only [hF]) (max 0 G) (le_max_left _ _)
  have hfd : 0 ≤ d₀ := by linarith only [hF,hF']
  have hfd' : 2 ≤ d₀ := by linarith only [hF,hF']
  obtain ⟨hH,hKH⟩ := hG H ((le_max_right _ _).trans hH')
  have hfβ := hfc.trans hc'
  refine ⟨d₀,α,f,scalarFactor C₀ R U,hf₀,hfβ,hfd',hα,hα₀,scalarFactor_large C₀ R U,?_⟩
  let C := max 1 Reading.charge
  filter_upwards [hf C f d₀ (le_max_left _ _) (le_max_right _ _) hf₀ hfc hF' C₀ K' H
      hC₀ hK' hH ((div_le_iff₀' q.beta).mp hKH), hw,hr,ht D₀ hD,hi f hf₀ hfβ d₀ hfd,
    eventually_ge_atTop |D₀|] with N hf hw hr ht hi hn
  intro A hNA _ g y _ _
  intro b r v σ L e a Q h₀ hrr hs ha hd hQ hq _
  obtain ⟨d,p,hsig,hline,hcheck⟩ := ht (U:=U) (H:=H) e (hi A hNA) (hr e)
  have hD₀ := hn.trans hNA
  obtain ⟨hprice,hrot⟩ := hf d p hsig hline hD₀ (hi A hNA) e.interior e.safe
    e.size e.small e.free (v:=v) (L:=L) e.positive e.unit e.mass e.slope e.terminal hcheck
  exact ⟨hw e d p hsig hline hD₀ hprice hrr hs ha hd hQ hq d₀ hfd',hrot y ⟨e.start,e.stop⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
