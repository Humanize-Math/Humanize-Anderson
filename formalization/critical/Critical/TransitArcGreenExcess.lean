import Critical.TransitArcGreenPieces
import Critical.AnnulusEvenExcess
import Critical.AnnulusEvenCore
import Critical.AnnulusFrozenPieces
noncomputable section
namespace Critical.Tangent.Even
open PAM4D FixedMass MeasureTheory Filter Set Critical.Shield.Alarm.OffBall
open scoped ENNReal FixedMass
set_option maxHeartbeats 260000
local instance greenPieceRebuildFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ρ a b r κ A H C : ℝ} {μ : Measure (ℕ → Ω)}
  {V : Type*} [NormedAddCommGroup V] {Y : (ℕ → Ω) → V}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


theorem GreenPieces.recover {S E : Set (ℕ → Ω)} (hS : MeasurableSet S) (hE : MeasurableSet E)
    {u c d : ℝ} (he : (ν₀).real E ≤ Real.exp (-256*u))
    (hY : Bound ((ν₀).restrict S) 256 Y c)
    (hp : Pieces W ρ 128 ((S \ E).indicator (fun z => ‖Y z‖)) a b r)
    (hd : r + c*Real.exp (-u) ≤ d) :
    GreenPieces W ((ν₀).restrict S) ρ Y a b d := by
  let G := fun z => ‖Y z‖
  have hh := hY.norm.indicator hS
  have hx := (hh.short E he).indicator hE
  let F := hh.measured.mk (S.indicator G)
  have hf : Measurable F := hh.measured.stronglyMeasurable_mk.measurable
  have hm : S.indicator G =ᵐ[ν₀] F := hh.measured.ae_eq_mk
  refine ⟨F,hf,?_,?_⟩
  · obtain ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,ht⟩ := hp
    refine ⟨Λ,m,π,Z,fun z => R z + ‖E.indicator (S.indicator G) z‖,hZ,hz,hl,h₁,h₂,
      (hR.add hx.norm (by decide)).mono hd,?_⟩
    filter_upwards [ht,hm] with z hq hf'
    rw [←hf',←add_assoc]
    refine le_trans ?_ (add_le_add hq le_rfl)
    change ‖S.indicator G z‖ ≤ ‖(S \ E).indicator G z‖ + ‖E.indicator (S.indicator G) z‖
    by_cases hzS : z ∈ S <;> by_cases hzE : z ∈ E <;> simp [hzS,hzE]
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hm] with z hz hz'
  rw [←hz',indicator_of_mem hz]
  exact (Real.norm_of_nonneg (norm_nonneg _)).ge

end Critical.Tangent.Even
