import Critical.TransitBoardSpeed
import Critical.TransitFlatLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000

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
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}






open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

def RecordedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∀ (_ : StandardBorelSpace Ω) (_ : Nonempty Ω), ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop,
    ∀ D > (0:ℝ), ∀ K ≥ (1:ℝ), ∃ C ≥ K, ∃ L ≥ (1:ℝ),
    400*C*(2400*R+1024/(β/2)^2) ≤ 1601*L ∧
    ∃ θ > (0:ℝ), θ ≤ 1/5000 ∧ ∃ S > (0:ℝ), ∃ V : ℝ,
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          ∀ hf : g.FreeLevel (levelState j w y c t),
          ∀ (h : g.Room (levelInput j w y c t))
            (p : FlatGrid (scale (j+1)) (β/2) θ) (r : Regime C (scale (j+1)) θ)
            (hr : Prepared p.cells (annulus (scale (j+1)) θ) (scale (j+1)) (Tangent.Radii.window (scale (j+1)) S))
            (hg : 0 < (levelInput j w y c t).2.1.2.1)
            (hq : (levelInput j w y c t).2.1.2.1^2 * scale (j+1) ≤ 64),
            ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E),
              let b := FlatBoard.create h p hr hf.around he
              b.RecordedData r hg hq L → b.RecordedRows r hg hq L V ∧ b.RecordedJump r hg hq L

theorem RecordedTests.survey {κ : ℝ} (h : RecordedTests W φ m B R κ)
    (hu : β ≤ 1/100000000) :
    SurveyTests W φ m B R κ := by
  left
  intro inst hn
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have hp := half_pos q.beta
  refine (h inst hn).mono fun T ht => ht.mono ?_
  rintro J hJ D hD K hK
  obtain ⟨C,hC,L,hL,hcost,θ,hθ,hs,S,hS,V,hJ⟩ :=
    hJ D hD (max K Tangent.Reading.charge) (hK.trans (le_max_left _ _))
  obtain ⟨hC,hconst⟩ := max_le_iff.mp hC
  have hc := hK.trans hC
  refine ⟨C,hc,L,hL,?_⟩
  filter_upwards [hJ,hh.eventually (Link.sufficient D T),
    hh.eventually (eventually_ge_atTop (128*D)),
    hh.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
      (eventually_ge_atTop (100*C*V))),
    hh.eventually (regime (zero_le_one.trans hc) hθ hs),
    hh.eventually (Tangent.Radii.fits hθ (by linarith only [hs])),
    hh.eventually (flat_grid hp (by linarith only [hu])),
    hh.eventually (FlatGrid.prepared hp hθ hS),
    hh.eventually Board.point_small] with j hj h₀ hm hprice hr hfit hgrid hprep hsmall
  have hv := scale_pos (j+1)
  obtain ⟨p⟩ := hgrid (hfit le_rfl (by linarith only [hv]))
  intro w y hend hfast g x a c hpath
  filter_upwards [hj hend hfast g hpath] with t ht hi hpt hf h
  have hx := hpath.safe t (Ioo_subset_Icc_self hi)
  obtain ⟨hg,hq⟩ := Plate.coupling (plate_at_base hx) hv le_rfl
  obtain ⟨E,he,hB⟩ := ht hi hpt hf h p hr (hprep p) hg hq
  let b := FlatBoard.create h p (hprep p) hf.around he
  have hd := b.recorded_data hr hg hq hpath hi hend h₀
    ((div_le_iff₀ hv).mpr (by linarith only [hm])) hL
  obtain ⟨hr',hj'⟩ := hB hd
  exact hr'.survey hj' hd.1 hK hC hL hcost hprice hconst (hsmall (hr.weak hg hq))

end Gauge
end Critical.Shield.Method.Vary
