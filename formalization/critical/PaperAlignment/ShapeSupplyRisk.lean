import Critical.ScalarRisk

/-! The local bound is uniform over the profile once the cell
estimates have been proved. Its threshold only uses the grid data. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance instShapeSupplyRisk : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

/-- A common asymptotic threshold valid simultaneously for all layer
indices, all Bernoulli parameters and all cells. -/
theorem supply_good_five {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N : ℝ in atTop, ∀ (φ : UnitTorusMollifier) (i : Cutoff), N ≤ i.length → i.length ≤ 2*N →
      s.potential/micro L B i ≤ Real.exp (6*N) →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (c : ℝ) (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ {R A : ℝ}, 0 < R → 0 ≤ A →
      m.GoodSites W φ i r B c d (matrixHeat G hG) hn j ((r.tiles j).region R) A s.δ →
      Seed.Local (supply P) (m.live W φ i r B c d (matrixHeat G hG) hn j)
        (m.cellsAt W φ i r B c d (matrixHeat G hG) hn j) ((r.tiles j).region R) A s.δ
        ((r.t (j+1))^2*Real.exp (-5*N)) := by
  obtain ⟨T,ht⟩ := s.good
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (8*(L+B+1)+2),
    fits s m.width.B,m.local_jump hl hb]
    with N hT hN hfit hjump φ i h₁ h₂ hv hn r j hj c d G hG hm hg hp R A hr ha h
  have hN' : 1 ≤ N := by linarith only [hN,hl,hb]
  have hn' : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hn' : 0 < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast Nat.succ_le_of_lt hn'
  have he := micro_bottom hl hb hN h₂
  let e := (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj) hr
  refine m.priced_local W φ i r B c d hn j A hG (hfit i h₁) hg hp (ht N hT i h₁)
    (base_clipped i B c d j hl hb hm) he hv hn' hj e ha (hjump i h₁ hn r j hj c d _) ?_
  intro p₀ ht' t
  obtain ⟨p,hp',h₀⟩ := h p₀ ht' t
  exact ⟨p,p.pay_five hN' hn.le ((Nat.floor_le i.length_pos.le).trans h₂)
    (he.trans (r.first _ hj)) hp',h₀⟩

end Method
end Critical.Shield

end
