COQC ?= coqc
COQFLAGS ?= -Q . ""

SRCS := \
	ListLengths.v \
	TwoSidedBlackboard.v \
	ReversibleMemory.v \
	UnifiedPilotState.v \
	PilotCESK.v \
	ReversibleSearch.v \
	ReversibleBVE.v

VOS := $(SRCS:.v=.vo)

.PHONY: all check clean

all: $(VOS)

ListLengths.vo: ListLengths.v
	$(COQC) $(COQFLAGS) $<

TwoSidedBlackboard.vo: TwoSidedBlackboard.v ListLengths.vo
	$(COQC) $(COQFLAGS) $<

ReversibleMemory.vo: ReversibleMemory.v ListLengths.vo
	$(COQC) $(COQFLAGS) $<

UnifiedPilotState.vo: UnifiedPilotState.v TwoSidedBlackboard.vo ReversibleMemory.vo
	$(COQC) $(COQFLAGS) $<

PilotCESK.vo: PilotCESK.v TwoSidedBlackboard.vo ReversibleMemory.vo UnifiedPilotState.vo
	$(COQC) $(COQFLAGS) $<

ReversibleSearch.vo: ReversibleSearch.v TwoSidedBlackboard.vo
	$(COQC) $(COQFLAGS) $<

ReversibleBVE.vo: ReversibleBVE.v TwoSidedBlackboard.vo
	$(COQC) $(COQFLAGS) $<

# CI from the repository root: make -C spec/reversible check
.PHONY: check-sources
check-sources:
	python3 check_proofs.py *.v

check: check-sources all
	@echo "Reversible proofs checked."

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux .lia.cache .nia.cache
