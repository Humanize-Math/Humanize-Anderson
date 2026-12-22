import Critical.AnnulusBallTimed
import Critical.AnnulusBallRecover
import Critical.JointOffLocal

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annularTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

structure RawInfo (Ω : Type) [MeasurableSpace Ω] where
  space : MeasurableSpace (ℕ → Ω)
  le : space ≤ MeasurableSpace.pi

def Separate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (v : Visit (law P : Measure (Space Ω)) scope) (κ : ℝ)
    (D : RawInfo Ω) : Prop :=
  ∃ y : UnitTorus, 0 < κ ∧ m.padding φ v.p.i v.p.r 0 ≤ κ*v.radius ∧
    ∀ X, MeasurableSet[D.space] X → ∀ k ≤ v.j,
      ∀ u, κ*v.radius ≤ u → m.padding φ v.p.i v.p.r k ≤ u →
      ∀ E, m.localized W φ v.p.i v.p.r k (Metric.ball y (3*u))ᶜ E →
        IndepSet X (restore W ⁻¹' E) ν₀

variable {D : RawInfo Ω} {X : Set (ℕ → Ω)}
  {F : Space Ω → (ℕ → Ω)}

theorem Separate.transfer (h : Separate W φ v κ D)
    (hX : MeasurableSet[D.space] X)
    (hF : MeasurePreserving F (supply P) ν₀)
    (he : ∀ᵐ u ∂supply P, ∀ k ≤ v.j,
      m.data W φ v.p.i v.p.r k (restore W (F u)) = m.data W φ v.p.i v.p.r k u) :
    Shielded W φ v (F ⁻¹' X) κ := by
  obtain ⟨y,hκ,h₀,h⟩ := h
  refine ⟨y,hκ,h₀,?_⟩
  intro k hk u hu hu' E hE
  have ha := h X hX k hk u hu hu' E hE
  obtain ⟨T,ht,rfl,_⟩ := hE
  let B := m.data W φ v.p.i v.p.r k ⁻¹' T
  have hb : MeasurableSet B := ht.preimage (m.data_measurable W φ v.p.i v.p.r k)
  have hc := hb.preimage (restore_measurable W)
  have hx := D.le _ hX
  have hp : F ⁻¹' (restore W ⁻¹' B) =ᵐ[supply P] B := by
    filter_upwards [he] with z hz
    exact congrArg (fun b => b ∈ T) (hz k hk)
  have hi : F ⁻¹' (X ∩ restore W ⁻¹' B) =ᵐ[supply P] ((F ⁻¹' X) ∩ B : Set (Space Ω)) := by
    filter_upwards [hp] with z hz
    exact congrArg (fun b => F z ∈ X ∧ b) hz
  apply (indepSet_iff_measure_inter_eq_mul (hx.preimage hF.measurable) hb _).mpr
  rw [←measure_congr hi,hF.measure_preimage (hx.inter hc).nullMeasurableSet,
    hF.measure_preimage hx.nullMeasurableSet,←measure_congr hp,
    hF.measure_preimage hc.nullMeasurableSet]
  exact ha.measure_inter_eq_mul

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Separate.threshold (h : Separate W φ v κ D)
    (hv : v.Trusted) {γ H : ℝ}
    (hno : ∀ A, ¬ ShieldTrial W φ v A κ γ H)
    (hE : ∃ T : Set (Tape v.j), MeasurableSet T ∧ A = m.data W φ v.p.i v.p.r v.j ⁻¹' T)
    (ha : A ⊆ v.site.relaxed) :
    let E := restore W ⁻¹' A
    (ν₀).real {z | Real.exp (-γ*v.p.i.length) <
      ((ν₀)[E.indicator (fun _ => (1:ℝ))|D.space]) z} ≤ Real.exp (-H*v.p.i.length) := by
  intro E
  obtain ⟨T,ht,he⟩ := hE
  have hm : MeasurableSet A := he ▸ ht.preimage (m.data_measurable W φ v.p.i v.p.r v.j)
  let a := Real.exp (-γ*v.p.i.length)
  let X := {z | a < ((ν₀)[E.indicator (fun _ => (1:ℝ))|D.space]) z}
  have hb : MeasurableSet E := hm.preimage (restore_measurable W)
  obtain ⟨hx,hp⟩ := conditional (μ := ν₀) (a := a) D.le hb
  obtain ⟨F,hF,hg⟩ := m.source_rebuild W φ v.p.i v.p.r v.j
  have hg' : F ⁻¹' (X ∩ E) ≤ᵐ[supply P] ((F ⁻¹' X) ∩ v.site.relaxed : Set (Space Ω)) := by
    filter_upwards [hg] with u hu
    rintro ⟨hu₁,hu₂⟩
    refine ⟨hu₁,ha ?_⟩
    change restore W (F u) ∈ A at hu₂
    rw [he,Set.mem_preimage,hu _ le_rfl] at hu₂
    rw [he]
    exact hu₂
  refine le_of_not_gt fun hlt => hno (F ⁻¹' X)
    ⟨hv,h.transfer hx hF hg,?_,?_⟩
  · rw [hF.measureReal_preimage (D.le _ hx).nullMeasurableSet]
    exact hlt.le
  rw [hF.measureReal_preimage (D.le _ hx).nullMeasurableSet]
  refine hp.trans ?_
  rw [← hF.measureReal_preimage ((D.le _ hx).inter hb).nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hg')

end Critical.Shield.Alarm.OffBall

