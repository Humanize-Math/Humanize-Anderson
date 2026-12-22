import PaperAlignment.AnchorHistory
import PaperAlignment.AnchorMass

noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance anchorPreparedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {β : ℝ} {L B N c x : ℝ} {i : Cutoff}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)

def enlarge {a b : ℝ} {M : KineticMatrix} (h : matrixCube M a) (hu : a ≤ b) :
    matrixCube M b := fun u v => (h u v).trans hu

structure Prepared (B : ℝ) (i : Cutoff) : Prop where
  start : Start φ (Seed.copy W 0) q.setup (2+1) B i.length i
  fit : Fits q.setup i.length ⌊i.length⌋₊ m.width.B
  near : 32*((⌊i.length⌋₊:ℝ)^4)⁻¹ ≤ 10*q.setup.δ/8

theorem prepare :
    ∀ᶠ B in atTop, ∀ (q : Seed.Plan β) (m : Method q.setup), ∀ᶠ L in atTop,
      ∀ i : Cutoff, i.length = L → Record.Corridor L i → Prepared W φ m B i := by
  obtain ⟨B₀,_,hB⟩ := start_large (β:=β) φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀] with B hb q m
  obtain ⟨T,hT⟩ := hB B hb q.setup (2+1) (by norm_num)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Frozen.reference_small q.setup)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (V+1),
    fits q.setup m.width.B] with L hl hv hf i hi hc
  subst L
  exact ⟨hT _ hl _ le_rfl (by linarith only [i.length_pos]) hc.strength,hf i le_rfl,
    (hV _ (by linarith only [hv,Nat.lt_floor_add_one i.length])).2⟩

variable {W φ m}
theorem Prepared.joint (v : Prepared W φ m B i)
    {G Gₐ : KineticMatrix} (hG : matrixCube G (1/16)) (hₐ : matrixCube Gₐ (1/128))
    (hs : ∀ a b, G a b = G b a) (hc : Record.Corridor i.length i)
    (hm : |c| ≤ 2*Real.exp (2*i.length))
    (hnear : ∀ j k, |G j k - Gₐ j k| ≤ ((⌊i.length⌋₊:ℝ)^4)⁻¹)
    (hx : |x| ≤ 2*β/1000) :
    Nonempty (Mesh q.setup i.length (micro (2+1) B i)) ∧
    ∀ r : Mesh q.setup i.length (micro (2+1) B i),
      let g := enlarge hG (show (1:ℝ)/16 ≤ 1/8 by norm_num)
      let a := enlarge hₐ (show (1:ℝ)/128 ≤ 1/8 by norm_num)
      let p := physical W φ m (2+1) B i.length i c x g a v.start.good.2.1.1 r
      Regular p ∧ p.a = matrixHeat Gₐ a ∧
      (∀ j, (p.pre j).ref.D = (matrixKinetic G g).D) ∧
      (∀ j ω, PreservesReal ((p.pre j).V ω)) ∧
      (∀ ω j, j ≤ r.k → ‖((p.pre j).V ω)‖ ≤ q.setup.potential/micro (2+1) B i) ∧
      (∀ ω j, j ≤ r.k → ∀ t, r.t j ≤ t → t ≤ (1+10*q.setup.δ/2)*r.t j →
        Screen.Lower (matrixHeat Gₐ a) (Screen.form ((p.pre j).A ω)) t (10*q.setup.δ) ∧
        Screen.Lower (matrixHeat G g) (Screen.form ((p.pre j).A ω)) t (10*q.setup.δ)) ∧
      ∀ ω j, j < r.k → ∀ (u : Fin (r.tiles j).n) k, k ≤ j →
        ∃ e : Earlier ((p.site j u).window ω) (10*q.setup.δ),
          e.s = r.t (k+1) ∧ e.A = (p.pre k).A ω := by
  refine ⟨v.start.grid_exists,?_⟩
  intro r g a p
  let d : Record.Point i.length 2 := ⟨i,c,G,hs,fun u t _ => g u t,hc,hm⟩
  have hp : Principal (matrixKinetic G g) := recorded_principal d hG
  have hh := point_mass rfl hm
  have hn := v.start.good.2.1.1
  refine ⟨physical_regular W φ m g a hn r v.fit v.start hp hh hx,rfl,
    fun j => (physical_symbols (x:=x) (c:=c) W φ m g a hn r j).1,
    physical_real W φ m g a hn r,physical_bound W φ m g a hn r v.fit v.start hp hh x,?_,?_⟩
  · exact physical_both W φ m g a hn r v.fit v.start hp hh hnear v.near x
  exact physical_earlier W φ m g a hn r v.fit v.start hp hh x

end Critical.Shield.Prescribed
