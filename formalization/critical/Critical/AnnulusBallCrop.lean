import Critical.AnnulusBallExterior
import Critical.TransitCloudMesh

/-! High-price off-ball tests on stopped records. The phase
and the marked zero mode may be selected before the probes. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallCropInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def activatedAt {t : ℝ} (ht : 0 < t) (F : (ℕ → Ω) → C(UnitTorus,ℝ))
    (i : Fin (Seed.cover (Real.sqrt_pos.mpr ht)).some.n) : Set (ℕ → Ω) :=
  {z | ∃ y, (Seed.cover (Real.sqrt_pos.mpr ht)).some.label y = i ∧ F z y ≠ 0}

def Crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {t : ℝ} (ht : 0 < t) (F : (ℕ → Ω) → C(UnitTorus,ℝ)) (κ M H : ℝ) :=
  ∀ (i : Fin (Seed.cover (Real.sqrt_pos.mpr ht)).some.n) (x : UnitTorus)
    (E : Set (ℕ → Ω)),
    MeasurableSet[(rawInfo W (Metric.closedBall x (κ * Real.sqrt t))).space] E →
      (ν₀).real (activatedAt ht F i ∩ E) ≤
        Real.exp (-κ*M)*(ν₀).real E + Real.exp (-H*M)

variable {a b t t' : ℝ} {F G : (ℕ → Ω) → C(UnitTorus,ℝ)}

theorem Crop.shift {ht : 0 < t} {ht' : 0 < t'} (h : Crop W ht F a M H)
    (he : t = t') (hf : F = G) (ha : 0 ≤ a) (hh : 0 ≤ H) (hM : b ≤ M) :
    Crop W ht' G a b H := by
  subst t' G
  intro i x E hE
  exact (h i x E hE).trans (add_le_add (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr ha))) measureReal_nonneg)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr hh))))

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem PeelControl.raw_crop (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∀ᶠ M in atTop, ∀ {N : ℝ} {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro (L+1) B i)) (j : ℕ),
      i.length = M → j < r.k →
      ObservedRecord W φ q m L B J rates (physical W φ m (L+1) B N i c x hG hn r) j →
      m.padding φ i r 0 ≤ κ*Real.sqrt (r.t (j+1)) →
      Crop W (r.pos (j+1)) (fun z => m.masksAt W φ i r (matrixKinetic G hG)
        (matrixHeat G hG) hn c (restore W z) j) κ M H := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.shield_forbid hl hb d hH hc hT hh hk hK hk'
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop T] with M hm N i c x G hG hn r j hi hj ho hp u y A ha
  subst M
  let p := physical W φ m (L+1) B N i c x hG hn r
  let v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨p,ho.1.origin,j,hj,u,fun k hk => (ho.2.1 k hk).safe⟩
  let D := rawInfo W (Metric.closedBall y (κ * Real.sqrt (r.t (j+1))))
  let S := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j u
  have he : ∃ U : Set (Tape v.j), MeasurableSet U ∧ S = m.data W φ v.p.i v.p.r v.j ⁻¹' U :=
    ⟨_,m.event_measurable i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j u,
      m.active_eq W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j u⟩
  have hs : S ⊆ v.site.relaxed :=
    (m.alarms W r (matrixHeat G hG) hn (original W φ i B c (matrixKinetic G hG)) j u).trans
      v.site.included
  have h₀ : Separate W φ v κ D := raw_separate W φ v y hκ hp le_rfl
  have he' : MeasurableSet (restore W ⁻¹' S) := by
    obtain ⟨U,hu,hU⟩ := he
    rw [hU]
    exact (hu.preimage (m.data_measurable _ _ _ _ _)).preimage (restore_measurable _)
  have hc' := h₀.threshold ho.2.1 (fun X => h₁ v X hm ho) he hs
  have hh' := Cloud.conditional D.le ha he' (Real.exp_pos _).le hc'
  exact hh'

end Critical.Shield.Method

